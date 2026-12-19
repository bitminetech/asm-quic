import Expected.QuicSetLossTimerRFCX86_64Return

namespace Quic.SetLossTimer.RFC9002.X86_64
open X86

set_option maxRecDepth 6000
set_option maxHeartbeats 900000

private theorem inside (bytes : List UInt8) (d : List UInt8 → Option Instr)
    (empty : d [] = none) (valid : d (bytes.drop n) = some i)
    (bound : bytes.length ≤ k) : n < k := by
  apply Classical.byContradiction
  intro h
  rw [List.drop_eq_nil_of_le (by omega), empty] at valid
  contradiction

private theorem spaceOnly (base pc : Val)
    (h : (pc - spaceBase base).toNat < 64) : ¬ (pc - base).toNat < 512 := by
  change (pc - (base + (-5584#64))).toNat < 64 at h
  rw [← BitVec.sub_sub] at h
  rw [BitVec.toNat_sub] at h
  have := (pc - base).isLt
  simp only [BitVec.toNat_neg, BitVec.toNat_ofNat] at h
  omega

private theorem periodOnly (base pc : Val)
    (h : (pc - ptoBase base).toNat < 192) :
    ¬ (pc - base).toNat < 512 ∧ ¬ (pc - spaceBase base).toNat < 64 := by
  change (pc - (base + (-5264#64))).toNat < 192 at h
  change _ ∧ ¬ (pc - (base + (-5584#64))).toNat < 64
  rw [← BitVec.sub_sub, BitVec.toNat_sub] at h
  rw [← BitVec.sub_sub, BitVec.toNat_sub (pc - base) (-5584#64)]
  have := (pc - base).isLt
  simp only [BitVec.toNat_neg, BitVec.toNat_ofNat] at h ⊢
  omega

variable {base ret : Val} {s t : Cpu} {es : List Quic.PTOPeriod.Event}

private theorem localPath (apart : Outside base (spaceBase base) (ptoBase base) ret)
    (run : Fetched base s es t) : Until base ret s t := by
  induction run with
  | done => exact .done _
  | @next s t i rest ok fetched tail ih =>
    have h : (s.rip - base).toNat < 464 :=
      inside (memoryImage base s.mem) decode rfl fetched (by
        simp only [memoryImage,List.length_map,List.length_range]; decide +kernel)
    refine .next (fun eq => (Nat.not_lt.mpr apart.1) (eq ▸ h)) ?_ ih
    have dispatch : (s.rip - base).toNat < 512 := by omega
    simp only [advance, if_pos, if_neg, dispatch, fetched] <;> rfl

private theorem spacePath (apart : Outside base (spaceBase base) (ptoBase base) ret)
    (run : Quic.Space.X86_64.Fetched (spaceBase base) s es t) : Until base ret s t := by
  induction run with
  | done => exact .done _
  | @next s t i rest ok fetched tail ih =>
    have h : (s.rip - spaceBase base).toNat < 64 :=
      inside (Quic.Space.X86_64.memoryImage (spaceBase base) s.mem) Quic.Space.X86_64.decode
        rfl fetched (by simp [Quic.Space.X86_64.memoryImage])
    refine .next (fun eq => (Nat.not_lt.mpr apart.2.1) (eq ▸ h)) ?_ ih
    simp only [advance, if_pos, if_neg, h, spaceOnly base _ h, fetched] <;> rfl

private theorem periodPath (apart : Outside base (spaceBase base) (ptoBase base) ret)
    (run : Quic.PTOPeriodUncapped.X86_64.FetchedFull (ptoBase base) s es t) : Until base ret s t := by
  induction run with
  | done => exact .done _
  | @next s t i rest ok fetched tail ih =>
    have h : (s.rip - ptoBase base).toNat < 192 :=
      inside (Quic.PTOPeriodUncapped.X86_64.memoryImage (ptoBase base) s.mem)
        Quic.PTOPeriodUncapped.X86_64.decodeFull rfl fetched (by
          simp only [Quic.PTOPeriodUncapped.X86_64.memoryImage,List.length_map,List.length_range]
          decide +kernel)
    have disj := periodOnly base _ h
    refine .next (fun eq => (Nat.not_lt.mpr apart.2.2) (eq ▸ h)) ?_ ih
    simp only [advance, if_pos, if_neg, disj.1, disj.2, fetched] <;> rfl

theorem AllFetched.untilReturn (apart : Outside base (spaceBase base) (ptoBase base) ret)
    (run : AllFetched base s es t) : Until base ret s t := by
  induction run with
  | done => exact .done _
  | timer h _ ih => exact Prefix.trans (localPath apart h) ih
  | space h _ ih => exact Prefix.trans (spacePath apart h) ih
  | period h _ ih => exact Prefix.trans (periodPath apart h) ih

end Quic.SetLossTimer.RFC9002.X86_64
