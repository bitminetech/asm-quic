import Proofs.QuicShellWaitX86Slot



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def Allowed (os : OS) (p : Key) (t : Cpu) (d : Region) :=
  (d.Valid ∧ ∀ v, d.Contains v → canonical v = true) ∧
    ∀ v, d.Contains v → transient os p v

theorem allowedEmpty : Allowed os p t ⟨0,0⟩ :=
  ⟨⟨by change 0+0 ≤ 2^64;decide,fun _ h => False.elim (Nat.not_lt_zero _ h.2)⟩,
    fun _ h => False.elim (Nat.not_lt_zero _ h.2)⟩

theorem allowedStack (e : Loaded .wait os l p s) (h : Stable os p s t)
    (i n : Nat) (fit : i+n ≤ frameSize .wait (profile os))
    (safe : i+n ≤ frameSize .wait (profile os)-48) :
    Allowed os p t ⟨plus (p.frame .wait (profile os)) i,n⟩ := by
  by_cases zero : n = 0
  · subst n
    refine ⟨⟨?_,?_⟩,?_⟩
    · change (plus (p.frame .wait (profile os)) i).toNat + 0 ≤ 2^64
      omega
    · intro v hit;exact False.elim (Nat.not_lt_of_ge hit.1 hit.2)
    · intro v hit;exact False.elim (Nat.not_lt_of_ge hit.1 hit.2)
  have g := e.geometry
  let a := plus (p.frame .wait (profile os)) i
  have addr : a.toNat = (p.frame .wait (profile os)).toNat + i :=
    frameAt g (by omega : 0 < n) fit
  have room := g.room i n fit (by omega)
  have low := g.low
  have top := g.frame_nat
  have valid : (Region.mk a n).Valid := by change a.toNat+n ≤ 2^64;omega
  have keep : ∀ v, (Region.mk a n).Contains v → transient os p v := by
    intro v hv
    change a.toNat ≤ v.toNat ∧ v.toNat < a.toNat+n at hv
    refine ⟨⟨Nat.le_trans room.1 hv.1,Nat.lt_of_lt_of_le hv.2 room.2⟩,?_⟩
    omega
  exact ⟨⟨valid,fun v hit => e.canonicalData _ (.inl (keep _ hit).1)⟩,keep⟩

theorem allowedRows (e : Loaded .wait os l p s) (h : Stable os p s t)
    {n : Nat} (len : n ≤ 4) :
    Allowed os p t ⟨Wait.arrayBase (profile os) p,Wait.stride os*n⟩ := by
  apply allowedStack e h
  all_goals cases os <;> simp [profile,Wait.arrayOffset,Wait.stride,frameSize,image] <;> omega

theorem allowedPair {d k : Region} (a : Allowed os p t d) (b : Allowed os p t k) :
    ∀ r ∈ [d,k], r.Valid ∧ ∀ v, r.Contains v → canonical v = true := by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · exact a.1
  · exact b.1

end Quic.ShellTime.X86_64.WaitProof
