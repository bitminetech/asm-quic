import Proofs.QuicRecordGoneRISCV64LossSetup
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


structure FrameStart (a : Invocation) (k : Site) (s : RAMMachine) (i : Nat) : Prop extends Launched a k s where
  base : HasWord s 25 ((buffers a).state)
  recPtr : HasWord s 18 (recordPtr a)
  connPtr : HasWord s 9 (connection a)
  ack : HasWord s 19 (acked a)
  cursor : HasWord s 23 (framePtr a i)
  remaining : HasWord s 22 (left a i)
  stateArg : HasWord s 10 (buffers a).state
  requestArg : HasWord s 11 ((buffers a).arg .linuxRV)
  first : getLocal (buffers a) (bytes a s) 0 = offsetWord a i
  extra : k = .loss → getLocal (buffers a) (bytes a s) 8 = conn a ∧
    getLocal (buffers a) (bytes a s) 16 = pn a

theorem frame_start (e : Loaded l a) {i : Nat} (k : Site)
    (h : Prepared a s i (callOffset k))
    (extra : k = .loss → getLocal (buffers a) (bytes a s) 8 = conn a ∧
      getLocal (buffers a) (bytes a s) 16 = pn a) :
    let t := launch (buffers a) k s
    Steps (buffers a).entry [callEvent (buffers a) k] s t ∧ FrameStart a k t i ∧
      View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  obtain ⟨call,entered,view⟩ := launch_site e h.toControl k h.pc h.scratch
  have same : bytes a (launch p k s) = bytes a s := bytes_mem_congr rfl
  refine ⟨call,⟨entered,
    launch_word p k h.base (by decide) (by decide) (by decide),
    launch_word p k h.recPtr (by decide) (by decide) (by decide),
    launch_word p k h.connPtr (by decide) (by decide) (by decide),
    launch_word p k h.ack (by decide) (by decide) (by decide),
    launch_word p k h.cursor (by decide) (by decide) (by decide),
    launch_word p k h.remaining (by decide) (by decide) (by decide),
    launch_word p k h.stateArg (by decide) (by decide) (by decide),
    launch_word p k h.requestArg (by decide) (by decide) (by decide),
    ?_,?_⟩,view⟩
  · rw [same];exact h.first
  · rw [same];exact extra

end Quic.RecordGone.RISCV64