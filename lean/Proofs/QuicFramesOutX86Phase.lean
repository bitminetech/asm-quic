import Proofs.QuicFramesOutX86ControlTests

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

def Opened (a : Invocation os) (s : Cpu) (i : Nat) :=
  Active a s i 0 ∧ Installed os.profile a.b (bytes a.initial.mem) (bytes s.mem) (dataSlots a)

theorem Opened.live {i : Nat} (e : Loaded l a) (h : Opened a s i) :
    Live a s i (starting a) := by
  refine ⟨h.1,_,h.2,DataView.initialState e.geometry e.fields ?_⟩
  intro v fit
  exact Quic.TPWrite.X86_64.read_word _ _ fit

theorem Opened.next {i j : Nat} {t : Cpu} (h : Opened a s i)
    (mem : t.mem = s.mem) (go : Active a t j 0) : Opened a t j := by
  refine ⟨go,?_⟩
  rw [congrArg bytes mem]
  exact h.2

def phaseTrace (a : Invocation os) := startLog a ++ phaseLog a.b

theorem dispatch (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c ((phaseTrace a).map Observation.step) a.initial t ∧
      Opened a t (if a.b.phase = 3 then 283 else 76) := by
  obtain ⟨u,beg,active,bank⟩ := prepare e c
  have base : Opened a u 65 := ⟨active,bank⟩
  obtain ⟨t,path,mem,go⟩ := phaseBranch e active bank
  refine ⟨t,?_,base.next mem go⟩
  rw [phaseTrace,List.map_append]
  exact .append beg (.block path (phaseScope e))

theorem dispatchAck (e : Loaded l a) (c : Children Cpu) (h : Opened a s 76) :
    ∃ t, Route engine os.profile a.b c ((rangesLog a.b).map Observation.step) s t ∧
      Opened a t (if a.b.ranges.length = 0 then 608 else 87) := by
  obtain ⟨t,path,mem,go⟩ := rangesBranch e h.1 h.2
  exact ⟨t,.block path (rangesScope e),h.next mem go⟩

theorem Opened.controls {i : Nat} (e : Loaded l a) (h : Opened a s i) :
    guardWord a.b s = a.b.flags.toBitVec := by
  have hit := (flagRange e.geometry).1
  have fit := subvalid e.geometry.state hit
  exact (Quic.TPWrite.X86_64.read_word _ _ fit).trans ((h.2.arenaWord e.geometry hit).trans ((Quic.TPWrite.X86_64.read_word _ _ fit).symm.trans e.fields.controls))

def closeGuardLog (b : Buffers) :=
  if b.flags &&& 512 = 0 then flagCloseLog b else flagCloseLog b ++ roomCloseLog b

def deferClose (b : Buffers) := b.flags &&& 512 = 0 ∨ 1184 - b.start < 24

instance (b : Buffers) : Decidable (deferClose b) := by unfold deferClose;infer_instance

theorem dispatchClose (e : Loaded l a) (c : Children Cpu) (h : Opened a s 283) :
    ∃ t, Route engine os.profile a.b c ((closeGuardLog a.b).map Observation.step) s t ∧
      Opened a t (if deferClose a.b then 1242 else 313) := by
  have eq : a.b.flags.toBitVec &&& 512 = 0 ↔ a.b.flags &&& 512 = 0 :=
    ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩
  obtain ⟨u,path,mem,go⟩ := flagClose e h.1 (h.controls e)
  by_cases pending : a.b.flags &&& 512 = 0
  · rw [if_pos (eq.mpr pending)] at go
    rw [closeGuardLog,if_pos pending,if_pos (show deferClose a.b from .inl pending)]
    exact ⟨u,.block path (flagCloseScope e),h.next mem go⟩
  · rw [if_neg (mt eq.mp pending)] at go
    obtain ⟨v,last,memory,step⟩ := roomClose e go e.geometry.start
    have test : deferClose a.b ↔ 1184 - a.b.start < 24 := by simp [deferClose,pending]
    rw [closeGuardLog,if_neg pending,List.map_append]
    simp only [test]
    exact ⟨v,.append (.block path (flagCloseScope e)) (.block last (roomCloseScope e)),
      h.next (memory.trans mem) step⟩

end Quic.FramesOut.X86_64
