import Proofs.QuicFramesOutRISCV64ControlTests

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

def Opened (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (i : Nat) :=
  Active l a s i 0 ∧ Installed .linuxRV a.b (bytes a a.initial) (bytes a s) (dataSlots a)

theorem Opened.live {i : Nat} (e : Loaded l a) (h : Opened l a s i) :
    Live l a s i (starting a) := by
  refine ⟨h.1,_,h.2,DataView.initialState e.geometry e.fields ?_⟩
  intro v fit
  exact mappedWord fit rfl

theorem Opened.next {i j : Nat} {t : RAMMachine} (h : Opened l a s i)
    (mem : t.mem = s.mem) (go : Active l a t j 0) : Opened l a t j := by
  refine ⟨go,?_⟩
  rw [bytes_mem_congr (a := a) mem]
  exact h.2

def phaseTrace (a : Invocation) := startLog a ++ phaseLog a.b

theorem dispatch (e : Loaded l a) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((phaseTrace a).map Observation.step) a.initial t ∧
      Opened l a t (if a.b.phase = 3 then 206 else 70) := by
  obtain ⟨u,beg,active,bank⟩ := prepare e c
  have base : Opened l a u 60 := ⟨active,bank⟩
  obtain ⟨t,path,mem,go⟩ := phaseBranch e active bank
  refine ⟨t,?_,base.next mem go⟩
  rw [phaseTrace,List.map_append]
  exact .append beg (.block path (phaseScope e))

theorem dispatchAck (e : Loaded l a) (c : Children RAMMachine) (h : Opened l a s 70) :
    ∃ t, Route engine .linuxRV a.b c ((rangesLog a.b).map Observation.step) s t ∧
      Opened l a t (if a.b.ranges.length = 0 then 474 else 78) := by
  obtain ⟨t,path,mem,go⟩ := rangesBranch e h.1 h.2
  exact ⟨t,.block path (rangesScope e),h.next mem go⟩

theorem Opened.controls {i : Nat} (e : Loaded l a) (h : Opened l a s i) :
    guardWord a.b s a = a.b.flags.toBitVec := by
  have hit := (flagRange e.geometry).1
  have fit := subvalid e.geometry.state hit
  exact (mappedWord fit rfl).trans ((h.2.arenaWord e.geometry hit).trans ((mappedWord fit rfl).symm.trans e.fields.controls))

def closeGuardLog (b : Buffers) :=
  if b.flags &&& 512 = 0 then flagCloseLog b else flagCloseLog b ++ roomCloseLog b

def deferClose (b : Buffers) := b.flags &&& 512 = 0 ∨ 1184 - b.start < 24

instance (b : Buffers) : Decidable (deferClose b) := by unfold deferClose;infer_instance

theorem dispatchClose (e : Loaded l a) (c : Children RAMMachine) (h : Opened l a s 206) :
    ∃ t, Route engine .linuxRV a.b c ((closeGuardLog a.b).map Observation.step) s t ∧
      Opened l a t (if deferClose a.b then 970 else 228) := by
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

end Quic.FramesOut.RISCV64
