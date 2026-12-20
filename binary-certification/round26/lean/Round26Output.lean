import Round26Heap

namespace SmallDiameterColoring.SIM26

private def emitError : Code := set 8 1

private def whileValid (body : Code) : Code :=
  .branch (.empty 8) body .skip

private def expectKind (kind : Nat) (body : Code) : Code :=
  eq 49 kind body emitError

private def expectAtom (address value : Nat) (body : Code) : Code :=
  seqs [copy address 61, heapRead 61 49 50 51, expectKind 0 (eq 50 value body emitError)]

private def appendColor (first second : Bool) : Code :=
  seqs [pushBit 48 first, pushBit 48 second]

/-- A positive two-bit color word starts with zero and ends with one. Its
    second bit is stored in one more list cell. -/
private def emitColorTwo : Code :=
  seqs [
    heapRead 60 49 50 51,
    expectKind 1 (.branch (.empty 51) (expectAtom 50 1 (appendColor false true)) emitError)
  ]

/-- Inspect the ordinary bit-list underlying `binaryTree (.nat color)`.
    Bank 52 holds the word root and bank 60 saves its tail across atom reads. -/
private def emitColorWord : Code :=
  .branch (.empty 52) (appendColor false false)
    (seqs [
      heapRead 52 49 50 51,
      expectKind 1 (seqs [
        copy 51 60,
        heapRead 50 49 57 58,
        expectKind 0 (eq 57 1
          (.branch (.empty 60) (appendColor true false) emitError)
          (eq 57 0 emitColorTwo emitError))
      ])
    ])

/-- A color is an expanded natural. Its payload is a shared reference to the
    unexpanded list of Boolean atoms. -/
private def emitColor : Code :=
  seqs [
    heapRead 56 49 50 51,
    expectKind 1 (seqs [copy 51 52, expectAtom 50 0 emitColorWord])
  ]

/-- Bank 54 is the reference to the current expanded list node. It is replaced
    by the expanded tail before reading the color, avoiding any tree copying. -/
private def emitListStep : Code :=
  seqs [
    heapRead 54 49 50 51,
    expectKind 1
      (.branch (.empty 50)
        (.branch (.empty 51) (clear 55) emitError)
        (seqs [
          copy 51 52,
          expectAtom 50 1 (seqs [
            heapRead 52 49 50 51,
            expectKind 1 (seqs [copy 50 56, copy 51 54, emitColor])
          ])
        ])),
    .branch (.empty 8) .skip (clear 55)
  ]

/-- The payload of a present answer contains the list and an expanded nil.
    Reading the tail marker validates its shape without copying the list. -/
private def emitPresent : Code :=
  seqs [
    heapRead 52 49 50 51,
    expectKind 1 (seqs [
      copy 50 54,
      heapRead 51 49 57 58,
      expectKind 1 (.branch (.empty 57)
        (.branch (.empty 58)
          (seqs [pushBit 48 true, set 55 1, .loop (.not (.empty 55)) emitListStep])
          emitError)
        emitError)
    ])
  ]

/-- Follow the shared heap starting at the expanded optional answer pointer in
    bank five. The destination is bank one, with bank eight reserved for a
    physical decoding fault. The scratch accumulator holds reverse output order
    until the final transfer. This procedure only uses the bit-stack DSL. -/
def emitAnswer : Code :=
  seqs [
    clear 48, clear 1,
    whileValid (seqs [
      heapRead 5 49 50 51,
      expectKind 1 (.branch (.empty 50)
        (.branch (.empty 51) (pushBit 48 false) emitError)
        (seqs [copy 51 52, expectAtom 50 1 emitPresent])),
      whileValid (reverseMove 48 1)
    ])
  ]

end SmallDiameterColoring.SIM26

