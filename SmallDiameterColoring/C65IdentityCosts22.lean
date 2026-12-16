import SmallDiameterColoring.C65IdentityProgram22

namespace SmallDiameterColoring.D3C65.Identity22
open Exec D3 SIM14 SIM14.Catalog20 Gain Gain.Physical19 Gain.Physical20 Gain.Control21
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
noncomputable section
attribute [local irreducible] program22

def preprocessingCoefficient22 : Nat :=
  (program22.length+1)*100000000*(ordinaryQuotientProgram20.length+1)+
    (program22.length+1)*10^35+3*program22.length+100

theorem preprocessing_polynomial22 {n : Nat} (G : EGraph n) (he : G.edges.length≤n*n) :
    propagationFee22 n+embeddingFee22 G+3*program22.length+100≤
      preprocessingCoefficient22*(n+100)^170 := by
  let Z:=(n+100)^170
  have zp:0<Z:=by dsimp only [Z];exact Nat.pow_pos (by omega)
  have sat:propagationFee22 n≤
      ((program22.length+1)*100000000*(ordinaryQuotientProgram20.length+1))*Z := by
    unfold propagationFee22
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (by omega : n+5≤n+100) 10).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have emb:embeddingFee22 G≤((program22.length+1)*10^35)*Z := by
    have base:=Nat.mul_le_mul_left (program22.length+1) (ordinary_embedding_polynomial20 G he)
    have power:(n+10)^14≤Z := (Nat.pow_le_pow_left (by omega : n+10≤n+100) 14).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
    have upper:=Nat.mul_le_mul_left ((program22.length+1)*10^35) power
    have lifted : (program22.length+1)*ordinaryEmbeddingFee20 G≤
        ((program22.length+1)*10^35)*Z := base.trans (by simpa only [Nat.mul_assoc] using upper)
    exact lifted
  have fixed:3*program22.length+100≤(3*program22.length+100)*Z:=Nat.le_mul_of_pos_right _ zp
  have sum:=Nat.add_le_add (Nat.add_le_add sat emb) fixed
  simpa only [preprocessingCoefficient22,Nat.add_mul,Nat.add_assoc] using sum

theorem language_price_full_events22 :
    ∃A : Nat,∀{n : Nat} (G : EGraph n) (s : State n),s.length≤3*n → G.edges.length≤n*n →
      DiameterAtMostThree (simpleOf G) →
      languagePrice22 G s≤A*(n+100)^170*
        (Gain.Solver18.articleEvents18 (decode19 (transformed22 G s))+1)^4 := by
  obtain ⟨A,bound⟩:=gain_article_price_full_events21
  refine ⟨preprocessingCoefficient22+A,?_⟩
  intro n G s hs he hd
  have gain:=bound (transformed22 G s) (transformed_canonical22 G s hs)
    (transformed_shadow22 G s ▸ hd)
  have prep:=preprocessing_polynomial22 G he
  have ep:0<(Gain.Solver18.articleEvents18 (decode19 (transformed22 G s))+1)^4 :=
    Nat.pow_pos (Nat.succ_pos _)
  have promoted:=prep.trans (Nat.le_mul_of_pos_right _ ep)
  have total:=Nat.add_le_add promoted gain
  apply (le_of_eq (show languagePrice22 G s=
    (propagationFee22 n+embeddingFee22 G+3*program22.length+100)+
      gainArticlePrice21 gainControlProgram21 gainControlNodeTariff21 (transformed22 G s) by
        unfold languagePrice22;omega)).trans
  simpa only [Nat.add_mul,Nat.mul_assoc] using total

end
end SmallDiameterColoring.D3C65.Identity22
