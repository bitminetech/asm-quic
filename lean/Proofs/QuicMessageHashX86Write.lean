import Proofs.QuicMessageHashX86Header

namespace Quic.MessageHash.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u : Cpu} {a : Val}


def putLength (m : Mem) (a : Val) := m.writeSize .q (offset a 720) 36

theorem lengthFrame (m : Mem) (a : Val) : Change m.read (putLength m a).read a 720 8 := by
  intro p away
  apply writeN_outside
  intro i hi eq
  exact away ⟨i,hi,eq.trans (addOffset _ _ _)⟩

theorem lengthBytes (m : Mem) (a : Val) : Matches (putLength m a).read a 720 lengthWord := by
  intro i hi
  change i < 8 at hi
  rw [← addOffset]
  change (m.writeN (offset a 720) 36 8).read _ = _
  rw [read_written_byte _ _ _ 8 _ hi (by decide)]
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem savedKept (e : Entry link base s) (r : Resumed base s u)
    (h : Change u.mem.read t.mem.read (tls s) 720 44) : saved s t := by
  have same (i : Nat) (fit : i ≤ 6) :
      t.mem.readSize .q (spillAddress s i) = u.mem.readSize .q (spillAddress s i) := by
    apply read_word_unchanged
    intro j hj
    apply h
    apply tlsExcluded e _ (by decide)
    have pos := slotByte e (n:=i) (by omega) (j:=j) hj
    have lower := e.stackLower
    unfold stackFree outside
    omega
  constructor
  · intro i hi
    exact (same _ hi).trans (r.stack.1 i hi)
  · have zero := same 0 (by decide)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at zero
    exact zero.trans r.stack.2

structure Written (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+135
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp - 104
  stack : saved s t
  effect : Effect s.mem.read t.mem.read (tls s) (count s)
  frame : preserved s t
  code : readsImage t.mem.read base x86Image

theorem written (e : Entry link base s) (r : Resumed base s u)
    (p : Progress (tls s) (transcript s) u.mem.read t.mem.read 36)
    (pc : t.rip = base+124) (live : t.ms = none) (bp : tls t = tls s)
    (sp : t.regs.rsp = s.regs.rsp - 104) : Written base s (op124 t) := by
  have eq : (op124 t).mem = putLength t.mem (tls s) := by rw [← bp];rfl
  obtain ⟨src,dst,frame⟩ := finish p (lengthFrame t.mem (tls s))
  have kept : preserved s (op124 t) := by
    intro a free awayDigest away
    rw [eq,frame a away]
    exact r.frame a free awayDigest
  refine ⟨?_,live,sp,?_,?_,kept,?_⟩
  · change t.rip + 11 = _
    rw [pc,BitVec.add_assoc];rfl
  · apply savedKept e r
    rwa [eq]
  · rw [eq]
    refine ⟨src,lengthBytes _ _,dst,?_⟩
    rintro _ a b ⟨i,hi,rfl⟩
    rw [frame _ b]
    exact r.frame _ (tlsAway e hi) a
  · apply imageKept e
    exact fun _ free away => kept _ free (awayRegion e away (by decide)) (awayRegion e away (by decide))

#print axioms written
end Quic.MessageHash.X86_64
