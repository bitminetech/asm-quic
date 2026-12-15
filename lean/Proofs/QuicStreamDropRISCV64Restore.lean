import Proofs.QuicStreamDropRISCV64Invoke

noncomputable section
namespace Quic.StreamDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}




variable {d : Links .linuxRV}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

theorem afterReceive (e : Loaded l a) (room : Room .linuxRV (buffers a))
    (ctl : Control a s)
    {input : RX.Input (bytes a s) (childArgs a d s)}
    (coords : childArgs a d s = receiveBuffers .linuxRV (buffers a))
    {t : RAMMachine} {es : List Event}
    (child : StreamDropRx.RISCV64.Behavior (childCall a d s input) t es) :
    HasWord t 2 (frame (buffers a)) ∧
    wordAt (bytes a t) (slot (buffers a) 24) = (buffers a).ret ∧ At (a := a) l t 82 ∧
    MemoryFrame (fun v => ¬ untouched .linuxRV (buffers a) v) (bytes a a.initial) (bytes a t) := by
  let p := buffers a
  let q := receiveBuffers .linuxRV p
  let c := childCall a d s input
  have cx : StreamDropRx.RISCV64.buffers c = q := coords
  obtain ⟨_,_,_,_,_,loop⟩ := child.loop
  have ret := loop.ret
  have mem := loop.mem
  rw [cx] at ret mem
  have kept : MemoryFrame (StreamDropRx.RISCV64.allowed q) (bytes a s) (bytes a t) := mem
  have outside : MemoryFrame (fun v => ¬ untouched .linuxRV p v) (bytes a a.initial) (bytes a t) := by
    refine (ctl.memory.weaken ?_).trans (kept.weaken ?_)
    · rintro v (st|stk) ok
      · exact ok.1 st
      · exact ok.2.1 stk
    · rintro v (st|stk) ok
      · exact ok.1 st
      · exact ok.2.2 stk
  have stack (v : Address) (hit : (p.stackRead .linuxRV).Contains v) :
      ¬ StreamDropRx.RISCV64.allowed q v := by
    rintro (st|stk)
    · exact e.geometry.stateApart (p.stackRead .linuxRV) (by simp [p]) _ st hit
    · exact room.frames _ hit stk
  have abi : ProtectedFrame a.footprint s t := loop.abi
  refine ⟨?_, ?_, ⟨?_,ctl.call.trans abi⟩,outside⟩
  · change t.regs.get? .x2 = some (frame p)
    rw [← abi.1 .x2 (by simp [ScratchRegister])]
    exact ctl.sp
  · refine Eq.trans ?_ ctl.saved.link
    apply congrArg (BitVec.ofNat 64)
    apply readLE_agree
    intro j hj
    have fit := stackFit e.geometry (d := 24) (by decide)
    have hit := offset_in e.geometry.stackValid fit.1 hj
    have endFit := fit.2.2
    have nat : (slot (buffers a) 24+BitVec.ofNat 64 j).toNat = (slot (buffers a) 24).toNat+j := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [← nat]
    exact kept _ (stack _ hit)
  · rw [← buffer_entry e]
    exact ret

end Quic.StreamDrop.RISCV64
