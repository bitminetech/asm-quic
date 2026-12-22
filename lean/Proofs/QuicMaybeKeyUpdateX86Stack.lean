import Expected.QuicMaybeKeyUpdateX86Resources
import Proofs.QuicMaybeKeyUpdateX86Decision
import Proofs.QuicMaybeKeyUpdateX86UpdateDirection

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.NextRxKeys.X86_64 (wordRead writeAwayPart)
open Quic.ExpandLabel.X86_64 (OS)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val} {os : OS} {v x y : Cpu}


theorem Start.low (e : Start base s) : (bottom s).toNat = s.regs.rsp.toNat - 1864 := by
  unfold bottom
  rw [BitVec.toNat_sub_of_le e.stackLower];rfl

theorem Start.slot (e : Start base s) : (inner s).toNat = s.regs.rsp.toNat - 16 := by
  have h := e.stackLower
  unfold inner
  rw [BitVec.toNat_sub_of_le (by change 16 ≤ s.regs.rsp.toNat;omega)];rfl

theorem Start.stack (e : Start base s) : Covers (bottom s) 1864 (inner s) 8 := by
  intro x hx
  have := e.stackLower
  unfold within at *
  rw [e.low]
  rw [e.slot] at hx
  omega

theorem Start.cover (e : Start base s) : Covers (bottom s) 1864 (bottom s) 1856 := by
  intro x hx
  unfold within at *
  omega

theorem widen {n k : Nat} (h : n ≤ k) (w : within a n base) : within a k base := by
  unfold within at *
  omega

theorem Start.push (e : Start base s) (t : Cpu) (v : Val) :
    Outside (bottom s) 1864 t.mem.read (t.mem.writeSize .q (inner s) v).read := by
  have := e.stackLower
  have := e.stackUpper
  intro a ha
  exact writeAwayPart _ _ _ (by rw [e.slot];omega) a (fun w => ha (e.stack a w))

theorem Start.separateRet (e : Start base s) (i : Nat) (hi : i < 8) :
    let a := atByte s.regs.rsp i
    ¬within (bottom s) 1864 a ∧ ¬writable (pointers base s) a ∧ ¬timerWrites s.regs.rbx a := by
  have low := e.stackLower
  have p := inside e.stackUpper hi
  have atStack : within (bottom s) 1872 (atByte s.regs.rsp i) := by
    unfold within at *
    rw [e.low];omega
  refine ⟨?_,fun w => e.layout.connection.apart _ (e.layout.writes (p:=pointers base s) w) atStack,?_⟩
  · unfold within at *
    rw [e.low];omega
  · rintro (w|w)
    · exact (e.layout.part (i:=2008) (k:=8) (by decide) (by decide)).apart _ w atStack
    · exact (e.layout.part (i:=2024) (k:=8) (by decide) (by decide)).apart _ w atStack

def Safe (base : Val) (s t : Cpu) :=
  ∀ a, ¬within (bottom s) 1864 a → ¬writable (pointers base s) a →
    ¬timerWrites s.regs.rbx a → t.mem.read a = s.mem.read a

theorem Safe.image (h : Safe base s t) (e : Start base s) :
    readsImage t.mem.read base x86Image := by
  intro i hi
  have range : i < 104 := by rw [show x86Image.length = 104 by decide +kernel] at hi;exact hi
  obtain ⟨free,no,nt⟩ := e.codeSeparate i range
  exact (h _ (fun w => free (widen (by decide) w)) no nt).trans (e.code i hi)

theorem Safe.ret (h : Safe base s t) (e : Start base s) :
    t.mem.readSize .q s.regs.rsp = returnPC s := by
  apply read_word_unchanged
  intro i hi
  obtain ⟨free,no,nt⟩ := e.separateRet i hi
  exact h _ free no nt

end Quic.MaybeKeyUpdate.X86_64
