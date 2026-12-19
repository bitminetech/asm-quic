import Proofs.QuicOnLossTimerARM64KeyInit
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {v : Address}

def handshakeFlags (a : Invocation os) :=
  wordAt (original a) (spaceBase a.b.connection .handshake)

structure KeyState (a : Invocation os) (pc : Nat) (v : Address) (s : State) : Prop where
  sel : Selection a pc 0 s
  value : reg s 9 = v

theorem flagsWord (e : Loaded load a) {m : Bytes} (h : View a.b m (original a)) :
    Registered.Word os.profile a.b m (spaceBase a.b.connection .handshake) (handshakeFlags a) := by
  have word := h.field e.geometry .handshake (off := 0) (by decide) (by decide)
  dsimp only at word
  rw [show (spaceBase a.b.connection .handshake) + BitVec.ofNat 64 0 = spaceBase a.b.connection .handshake from BitVec.add_zero _] at word
  exact word

def readKeysLog (p : Buffers) : List Event :=
  [⟨p.entry + 360, 4, [(.read, spaceBase p.connection .handshake,8)]⟩]

theorem readKeysScope (e : Loaded load a) :
    Scoped os.profile a.b (readKeysLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 360) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, spaceBase a.b.connection .handshake,8) from (flagsWord e (fun _ _ => rfl)).scope))) ?_
  exact Scoped.empty

theorem readKeys (e : Loaded load a) (c : Selection a 360 0 s)
    (ptr : reg s 0 = spaceBase a.b.connection .handshake) :
    ∃ z, Runs a (readKeysLog a.b) s z ∧ KeyState a 364 (handshakeFlags a) z := by
  have h := c.ready
  have w := flagsWord e h.view
  have p := h.here
  let u91 := opf9400009 s
  have r90 := site90 e p (by rw [ptr];exact p.frame.read e _ _ w.scope)
  have p91 : At a u91 364 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r90
  refine ⟨u91,?_,⟨⟨⟨p91,h.sp,h.bank,h.vector,h.thread,h.fpsr,h.reserved,h.x25,h.x26,h.x27,h.x28⟩,h.view,h.state,h.conn⟩,c.value⟩,?_⟩

  · simp only [observe,ptr] at run
    exact run
  · change s.mem.read64 (reg s 0) = _
    rw [ptr,read_word _ _ w.fit];exact w.value

end Quic.OnLossTimer.ARM64
