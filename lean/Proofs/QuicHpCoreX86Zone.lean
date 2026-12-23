import Proofs.QuicHpCoreX86Ops
import Proofs.QuicHkdfExtractDelta

namespace Quic.HpCore.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


theorem Entry.low (e : Entry os base s) : (bottom s).toNat = s.regs.rsp.toNat - 1616 := by
  unfold bottom
  rw [BitVec.toNat_sub_of_le (show (1616 : Val).toNat ≤ s.regs.rsp.toNat from e.stackLower)]
  rfl

theorem Entry.off (e : Entry os base s) : stackFree s a ↔ ¬ within (bottom s) 1624 a := by
  rw [stackFree,outside,within,e.low]
  omega


structure Fixed (s : Cpu) (m : Mem) : Prop where
  same : ∀ a, stackFree s a → m.read a = s.mem.read a
  stable : Stable s m

theorem initial (e : Entry os base s) : Fixed s (spills s 6) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro a ha
  apply prologueAway e 6 (by decide)
  unfold stackFree outside at ha
  unfold outside
  omega

theorem Fixed.code (f : Fixed s m) (e : Entry os base s) :
    readsImage m.read base (x86Image (win os)) := f.stable.code e

theorem Fixed.write (f : Fixed s m) (e : Entry os base s) (v : Val)
    (a : Val) (lo : s.regs.rsp.toNat-1616 ≤ a.toNat)
    (hi : a.toNat + 8 ≤ s.regs.rsp.toNat-48) : Fixed s (m.writeSize .q a v) := by
  have unchanged (p : Val) (away : stackFree s p ∨ s.regs.rsp.toNat-48 ≤ p.toNat) :
      (m.writeSize .q a v).read p = m.read p := by
    apply writeN_outside
    intro j hj eq
    change j < 8 at hj
    have byte := congrArg BitVec.toNat eq
    have := s.regs.rsp.isLt
    rw [offset_nat a j (by omega)] at byte
    unfold stackFree outside at away
    omega
  constructor
  · intro p hp
    exact (unchanged p (.inl hp)).trans (f.same p hp)
  · intro p hp
    refine (unchanged p ?_).trans (f.stable p hp)
    exact hp.imp And.left And.left

def staging (s : Cpu) := s.regs.rsp-184

theorem Fixed.store (f : Fixed s m) (e : Entry os base s) (v : Val) (i : Nat)
    (fit : i+8 ≤ 136) : Fixed s (m.writeSize .q (staging s + BitVec.ofNat 64 i) v) := by
  have := e.stackLower
  have lt := s.regs.rsp.isLt
  have pos : (staging s).toNat = s.regs.rsp.toNat-184 := by
    unfold staging
    rw [BitVec.toNat_sub_of_le (show (184 : Val).toNat ≤ _ from (show 184 ≤ s.regs.rsp.toNat by omega))]
    rfl
  apply f.write e
  all_goals rw [offset_nat _ _ (by omega)]; omega

theorem Fixed.link (f : Fixed s m) (e : Entry os base s) (v : Val) :
    Fixed s (m.writeSize .q (spot s 1424) v) := by
  have := e.stackLower
  have lt := s.regs.rsp.isLt
  have low := e.low
  apply f.write e
  all_goals unfold spot atByte; rw [offset_nat _ _ (by omega)]; omega

end Quic.HpCore.X86_64
