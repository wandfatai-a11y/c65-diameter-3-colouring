import Round26Machine

namespace SmallDiameterColoring.SIM26

/-- Prepend a delimiter-terminated unary field to a tape. Bank 47 is private
    to the writer. The source must be a unary register distinct from the tape. -/
def putNat (src tape : Nat) : Code :=
  seqs [copy src 47, pushBit tape true,
    .loop (.not (.empty 47)) (seqs [dec 47, inc tape])]

/-- Read an unsigned unary field, consuming the delimiter. An absent delimiter
    sets the decoding fault register, keeping invalid records distinguishable. -/
def getNat (tape dst : Nat) : Code :=
  seqs [clear dst,
    .loop (.head tape false) (seqs [dec tape, inc dst]),
    .branch (.head tape true) (dec tape) (set 8 1)]

/-- Bank 2 stores the newest heap cell first. The heap grows by three fields per
    cell. Addresses are one-based by allocation order and never move. -/
def heapAlloc (kind left right dst : Nat) : Code :=
  seqs [putNat right 2, putNat left 2, putNat kind 2, inc 3, copy 3 dst]

private def saveHeapBit : Code := .atom (.transfer 2 32)

private def skipField : Code :=
  seqs [.loop (.head 2 false) saveHeapBit,
    .branch (.head 2 true) saveHeapBit (set 8 1)]

private def getHeapField (dst : Nat) : Code :=
  seqs [clear dst, .loop (.head 2 false) (seqs [saveHeapBit, inc dst]),
    .branch (.head 2 true) saveHeapBit (set 8 1)]

/-- Lookup scans the newest-first tape and restores its consumed prefix.
    A null address returns kind two, an out-of-range address kind three, and an
    address of a cell its stored kind and fields. No cell or pointer content is
    expanded into a tree. The address and output IDs are pairwise distinct. -/
def heapRead (address kind left right : Nat) : Code :=
  seqs [clear left, clear right, .branch (.empty address) (set kind 2)
    (seqs [
      copy 3 33, copy address 34,
      .loop (.not (.empty 34)) (seqs [dec 34,
        .branch (.empty 33) (set 35 1) (dec 33)]),
      .branch (.empty 35)
        (seqs [
          clear 32,
          .loop (.not (.empty 33)) (seqs [
            dec 33, skipField, skipField, skipField
          ]),
          getHeapField kind, getHeapField left, getHeapField right, reverseMove 32 2
        ])
        (set kind 3),
      clear 35
    ])]

end SmallDiameterColoring.SIM26

