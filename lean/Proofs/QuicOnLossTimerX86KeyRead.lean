import Proofs.QuicOnLossTimerX86KeyInit
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {v : Address}

def handshakeFlags (a : Invocation os) :=
  wordAt (original a) (spaceBase a.b.connection .handshake)

structure KeyState (a : Invocation os) (pc : Nat) (v : Address) (s : Cpu) : Prop where
  sel : Selection a pc 0 s
  value : s.regs.rcx = v

theorem flagsWord (e : Loaded load a) {m : Bytes} (h : View a.b m (original a)) :
    Registered.Word os.profile a.b m (spaceBase a.b.connection .handshake) (handshakeFlags a) := by
  have word := h.field e.geometry .handshake (off := 0) (by decide) (by decide)
  dsimp only at word
  rw [show (spaceBase a.b.connection .handshake) + BitVec.ofNat 64 0 = spaceBase a.b.connection .handshake from BitVec.add_zero _] at word
  exact word

def readKeysLog (p : Buffers) : List Event :=
  [⟨p.entry + 368, 3, [(.read, spaceBase p.connection .handshake,8)]⟩]

theorem readKeysScope (e : Loaded load a) :
    Scoped os.profile a.b (readKeysLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 368) (w := 3) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, spaceBase a.b.connection .handshake,8) from (flagsWord e (fun _ _ => rfl)).scope))) ?_
  exact Scoped.empty

theorem readKeys (e : Loaded load a) (c : Selection a 368 0 s)
    (ptr : s.regs.rax = spaceBase a.b.connection .handshake) :
    ∃ z, Runs a (readKeysLog a.b) s z ∧ KeyState a 371 (handshakeFlags a) z := by
  have h := c.ready
  have w := flagsWord e h.view
  have p := h.here
  let u94 := op488b08 s
  have r93 := site93 e p
  have p94 : At a u94 371 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r93
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  refine ⟨u94,?_,⟨⟨⟨p94,h.sp,h.bank,h.ambient⟩,h.view,h.state,h.conn⟩,c.value⟩,?_⟩

  · simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,ptr,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · change s.mem.readSize .q (s.regs.rax+0) = _
    rw [show s.regs.rax+0 = s.regs.rax from BitVec.add_zero _,ptr,read_word _ _ w.fit]
    exact w.value

end Quic.OnLossTimer.X86_64
