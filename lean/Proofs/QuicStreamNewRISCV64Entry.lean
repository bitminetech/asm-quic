import Proofs.QuicStreamNewRISCV64Alloc

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

def startLog (p : Buffers) :=
  pushLog p ++ (connectLog p ++ (tableLog p ++ (strideLog p ++ allocLog p)))

theorem enter (e : Loaded load a) :
    ∃ t, Runs a (startLog (buffers a)) a.initial t ∧ AllocCall a t := by
  obtain ⟨u,save,init⟩ := push_all e
  obtain ⟨v,prep,ctl,pc,req⟩ := connect e init
  obtain ⟨w,table,ctl',pc',req',base,a0,a1,x⟩ :=
    read_table e ctl pc req
  obtain ⟨y,write,ready,req'',base',a0',a1'⟩ :=
    stage_stride e ctl' pc' x req' base a0 a1
  obtain ⟨t,call,h⟩ := call_alloc e ready req'' base' a0' a1'
  exact ⟨t,save.append (prep.append (table.append (write.append call))),h⟩

theorem input_address (a : Invocation) :
    inputCell (buffers a) = inCell .linuxRV (buffers a) := by rfl

theorem output_address (a : Invocation) :
    outputCell (buffers a) = outCell .linuxRV (buffers a) := by rfl

theorem AllocCall.key_eq (e : Loaded load a) (k : AllocCall a s) :
    Quic.AllocSlot.RISCV64.key a.calls.alloc.actualEntry ⟨s,a.physical,a.footprint⟩ =
      key .linuxRV (buffers a) a.input.layout (selected a.input.layout (original a)) := by
  have stride : readLE (bytes a s) (inCell .linuxRV (buffers a)).toNat 8 = 352 := by
    rw [← input_address]
    have small : readLE (bytes a s) (inputCell (buffers a)).toNat 8 < 2^64 :=
      Quic.StreamDropRx.readLE_bound _ _ _
    have same := congrArg BitVec.toNat k.stride
    simp only [wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at same
    exact same
  have room := Resources.room (p := buffers a) a.input
  have hdr : Quic.StreamFree.Header a.input.layout.base (original a) :=
    (show Input a.input.layout (buffers a).extent (original a) (request a) a.input.members from a.input.input).header
  have key := k.view.allocKey e.geometry room hdr stride
  change Quic.AllocSlot.Registered.publicKey a.calls.alloc.actualEntry
    (reg s .x10) (reg s .x11) (reg s .x12) (reg s .x13) (reg s .x2) (reg s .x1) (bytes a s) = _
  have r10 : reg s .x10 = ptr (buffers a) a.input.layout.base.table := by
    have h : s.regs.get? .x10 = some (ptr (buffers a) a.input.layout.base.table) := k.a0
    simp [reg,h]
  have r11 : reg s .x11 = (buffers a).state + 936 := by
    have h : s.regs.get? .x11 = some ((buffers a).state + 936) := k.a1
    simp [reg,h]
  have r12 : reg s .x12 = inputCell (buffers a) := by
    have h : s.regs.get? .x12 = some (inputCell (buffers a)) := k.a2
    simp [reg,h]
  have r13 : reg s .x13 = outputCell (buffers a) := by
    have h : s.regs.get? .x13 = some (outputCell (buffers a)) := k.a3
    simp [reg,h]
  have r2 : reg s .x2 = (buffers a).stackBase .linuxRV := by
    have h : s.regs.get? .x2 = some ((buffers a).stackBase .linuxRV) := k.sp
    simp [reg,h]
  have r1 : reg s .x1 = resume .linuxRV (buffers a) (allocOff .linuxRV) := by
    have h : s.regs.get? .x1 = some (resume .linuxRV (buffers a) (allocOff .linuxRV)) := k.link
    simp [reg,h]
  rw [r10,r11,r12,r13,r1,r2,input_address,output_address]
  exact key

theorem alloc_stack (e : Loaded load a) :
    ((buffers a).stackBase .linuxRV).toNat % 16 = 0 := by
  have h : (buffers a).sp.toNat % 16 = 0 := e.stackAligned
  have lo := e.geometry.stackNonWrapping
  rw [e.geometry.baseNat]
  rw [(sizes (buffers a)).stack] at lo ⊢
  omega

end Quic.StreamNew.RISCV64
