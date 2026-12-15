import Expected.QuicTPIntX86_64Bounds
import Proofs.QuicTPIntReference

namespace Quic.TPInt.X86_64

open X86

private theorem widthCount (base : Val) (n : Nat) (s t : Cpu) (pcs : List Val)
    (h : widthRun base n s = some (t,pcs)) : pcs.length = n := by
  induction n generalizing s pcs with
  | zero => simp [widthRun] at h; simp [h.2.symm]
  | succ n ih =>
    simp only [widthRun, bind, Option.bind] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · simp only [] at h
        split at h
        · contradiction
        · rename_i out heq
          obtain ⟨r,rs⟩ := out
          simp only [pure,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          simp [ih _ _ heq]

private theorem writerCount (base : Val) (n : Nat) (s t : Cpu)
    (events : List Quic.Vput.X86_64.Observation)
    (h : Quic.Vput.X86_64.run base n s = some (t,events)) : (writerPCs events).length = n := by
  induction n generalizing s events with
  | zero => simp [Quic.Vput.X86_64.run] at h; rw [h.2]; rfl
  | succ n ih =>
    simp only [Quic.Vput.X86_64.run, bind, Option.bind] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i op hf
        simp only [] at h
        split at h
        · contradiction
        · rename_i out heq
          obtain ⟨r,rs⟩ := out
          simp only [pure,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          have one : (writerPCs (Quic.Vput.X86_64.observe s op)).length = 1 := by
            unfold Quic.Vput.X86_64.observe writerPCs
            dsimp
            split <;> rfl
          have append : writerPCs (Quic.Vput.X86_64.observe s op ++ rs) =
              writerPCs (Quic.Vput.X86_64.observe s op) ++ writerPCs rs := by
            simp only [writerPCs,List.filterMap_append]
          rw [append,List.length_append,one,ih _ _ heq]
          omega

private theorem stageControl (base : Val) (stage : Fin 3) (s t : Cpu) (n : Nat)
    (run : StageRun base stage s t n) : ∃ pcs, StageControl base stage s t n pcs ∧ pcs.length ≤ 76+n := by
  obtain ⟨u,i,r,c,events,bridge,_,setup,_,leaf,copy,loop⟩ := run.execution
  have count := writerCount _ _ _ _ _ leaf
  have limit : Quic.Vput.X86_64.fuel i ≤ 59 := by
    by_cases h1 : (Quic.Vput.X86_64.value i).toNat < 64 <;>
      by_cases h2 : (Quic.Vput.X86_64.value i).toNat < 16384 <;>
      by_cases h4 : (Quic.Vput.X86_64.value i).toNat < 1073741824 <;>
      cases f : Quic.Vput.fits (Quic.Vput.X86_64.value i) (Quic.Vput.X86_64.available i) <;>
      simp (config := {contextual := true}) [Quic.Vput.X86_64.fuel,Quic.Vput.widthClass,h1,h2,h4,f]
  have bridgeMax : (bridgePCs base stage).length ≤ 3 := by
    simp only [bridgePCs,List.length_map]
    split
    · decide
    · split <;> decide
  have setupMax : (writerSetupPCs base stage).length = 7 := rfl
  have copyMax : (copySetupPCs base stage).length = 6 := rfl
  refine ⟨_,⟨u,i,r,c,events,bridge,setup,leaf,copy,loop,rfl⟩,?_⟩
  simp only [List.length_append,List.length_replicate]
  omega

private theorem finishControl (base : Val) (s t : Cpu) (n : Nat)
    (run : FinishRun base s t n) : ∃ pcs, FinishControl base s t n pcs ∧ pcs.length ≤ 20+n := by
  obtain ⟨g,gate,rest⟩ := run.steps
  by_cases short : s.regs.r14.toNat < n
  · rw [if_pos short] at rest
    refine ⟨capacityPCs base,⟨g,gate,?_⟩,?_⟩
    · rw [if_pos short]
      exact ⟨rest,rfl⟩
    · have len : (capacityPCs base).length = 7 := rfl
      omega
  · rw [if_neg short] at rest
    obtain ⟨c,f,start,copy,close⟩ := rest
    let pcs := capacityPCs base ++ publicationPCs base ++ List.replicate (n+1) (address base 296) ++
      [address base 298,address base 301]
    refine ⟨pcs,⟨g,gate,?_⟩,?_⟩
    · rw [if_neg short]
      exact ⟨c,f,start,copy,close,rfl⟩
    · simp [pcs,capacityPCs,publicationPCs]; omega

theorem bounds_equal : BoundsExpected := by
  intro base s t wire run
  obtain ⟨p,a,b,z,f,hi,hv,_,_,_,_,_,_,_,first,r0,r1,r2,wireDef,last,close⟩ := run.execution
  obtain ⟨i,w,start,widthEntry,width⟩ := first.steps
  obtain ⟨c0,h0,k0⟩ := stageControl _ _ _ _ _ r0
  obtain ⟨c1,h1,k1⟩ := stageControl _ _ _ _ _ r1
  obtain ⟨c2,h2,k2⟩ := stageControl _ _ _ _ _ r2
  obtain ⟨e,he,ke⟩ := finishControl _ _ _ _ last
  have wLen := widthCount _ _ _ _ _ width
  have wMax : Quic.Vlen.X86_64.fuel i ≤ 14 := by
    unfold Quic.Vlen.X86_64.fuel
    dsimp
    split
    · decide
    · split
      · decide
      · split <;> decide
  have len : wire.length = (stagedID p hi).length + (stagedValueLength p hv).length +
      (stagedValue p hv).length := by simp [wireDef,Nat.add_assoc]
  have maxWire : wire.length ≤ 17 := by
    have ref := Quic.TPInt.reference_equal (UInt64.ofBitVec p.regs.r13) (UInt64.ofBitVec p.regs.r12) 24 hi hv
    simpa only [wireDef,stagedID,stagedValueLength,stagedValue,List.append_assoc] using ref.2.2.2.1
  refine ⟨_,⟨i,p,a,b,z,f,w,c0,c1,c2,e,hi,hv,start,width,h0,h1,h2,wireDef,he,close,rfl⟩,?_⟩
  have pr : (prefixPCs base).length = 14 := rfl
  have en : (restorePCs base).length = 8 := rfl
  simp only [List.length_append]
  omega

end Quic.TPInt.X86_64
