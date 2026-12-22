import Proofs.QuicOnFinX86Ops
import Proofs.QuicOnFinX86Jump
import Proofs.QuicOnFinX86Restore
import Proofs.QuicOnFinMemory
import Proofs.QuicHkdfExtractDelta

namespace Quic.OnFin.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

theorem Entry.low (e : Entry os base s) : (bottom s).toNat = s.regs.rsp.toNat - 1992 := by
  unfold bottom
  rw [BitVec.toNat_sub_of_le (show (1992 : Val).toNat ≤ s.regs.rsp.toNat from e.stackLower)]
  rfl

theorem Entry.off (e : Entry os base s) : stackFree s a ↔ ¬ within (bottom s) 2000 a := by
  rw [stackFree,outside,within,e.low]
  omega

theorem readByteWrite (m : Mem) (p a v : Val) :
    (m.writeSize .b p v).read a = if a = p then v.setWidth 8 else m.read a := by
  by_cases e : a = p
  · subst a; simp [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read, Mem.write]
  · simp [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read_write_ne, e]

theorem Entry.apart (e : Entry os base s)
    (ha : free s a ∨ (s.regs.rsp.toNat-48 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat+8)) :
    ¬ within (s.regs.rbp+616) 32 a ∧ ¬within (bottom s) 1944 a := by
  rcases ha with h | h
  · have hs := e.off.mp h.1
    exact ⟨h.2,fun w => hs ⟨w.1,by have := w.2;omega⟩⟩
  · have hs : within (bottom s) 2000 a := by rw [within,e.low];have := e.stackLower;omega
    exact ⟨fun w => e.buffers.tls.apart _ (e.buffers.digest w) hs,
      by rw [within,e.low];have := e.stackLower;omega⟩

def pushed (base : Val) (s : Cpu) := (spills s 6).writeSize .q (s.regs.rsp-176) (base+74)

theorem pushAway (e : Entry os base s) (ha : outside a (s.regs.rsp.toNat-176) 8) :
    (pushed base s).read a = (spills s 6).read a := by
  apply writeN_outside
  intro j hj eq
  change j < 8 at hj
  have k := slotByte e (n:=22) (by decide) hj
  change (s.regs.rsp-176+BitVec.ofNat 64 j).toNat = _ at k
  have eq' := congrArg BitVec.toNat eq
  unfold outside at ha
  omega

theorem pushedStable (e : Entry os base s) (h : Stable s (spills s 6)) :
    Stable s (pushed base s) := by
  intro a ha
  apply Eq.trans _ (h a ha)
  apply pushAway e
  have lo := e.stackLower
  have k := (e.apart ha).2
  rw [within,e.low] at k
  unfold outside
  omega

theorem before (e : Entry os base s) :
    Quic.FinishedMac.Outside (bottom s) 2000 s.mem.read (pushed base s).read := by
  have sep : ∀ a, ¬within (bottom s) 2000 a → outside a (s.regs.rsp.toNat-176) 8 ∧
      outside a (s.regs.rsp.toNat-1992) 1992 := by
    intro a h
    rw [within,e.low] at h
    have := e.stackLower
    unfold outside
    omega
  intro a ha
  rw [pushAway e (sep _ ha).1]
  exact prologueAway e 6 (by decide) (sep _ ha).2

theorem Entry.scratch (e : Entry os base s) :
    (s.regs.rsp-136).toNat = (bottom s).toNat + 1856 := by
  rw [e.low,BitVec.toNat_sub_of_le]
  · change s.regs.rsp.toNat-136 = _
    have := e.stackLower
    omega
  · change 136 ≤ s.regs.rsp.toNat
    have := e.stackLower
    omega

theorem Entry.room (e : Entry os base s) :
    Quic.ExpandLabel.Span (bottom s) 1824 (s.regs.rsp-136) 32 := by
  have := e.stack.fits
  constructor
  · rw [e.scratch];omega
  · intro a ha
    rw [within,e.scratch] at ha
    unfold within
    omega

theorem Entry.temp (e : Entry os base s) (a : Val) (ha : within (s.regs.rsp-136) 32 a) :
    within (bottom s) 2000 a := by
  rw [within,e.scratch] at ha
  unfold within
  omega

end Quic.OnFin.X86_64
