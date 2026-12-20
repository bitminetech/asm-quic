import Proofs.RISCV64ResidentWord
import Proofs.QuicOnClientHelloRISCV64Arrival

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
variable {origin t : RAMMachine} {cur : Address} {hi lo : UInt8} {k : Field} {n : Nat}

structure Back (l : Load .linuxRV) (a : Invocation) (k : Field) (origin t : RAMMachine)
    (cur : Address) (n : Nat) : Prop where
  pc : At (a := a) l t (callOffset k + 4)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  status : HasWord t 10 0
  kept : ∀ {j v}, xreg j ≠ .x1 → xreg j ≠ .x10 → xreg j ≠ .x11 → xreg j ≠ .x12 →
    xreg j ≠ .x13 → xreg j ≠ .x14 → HasWord origin j v → HasWord t j v
  reply : Reply .linuxRV a.b (bytes a origin) (bytes a t) cur n

theorem decoderStore (e : Loaded l a) (ctrl : ControlsAgree s t) (v : Address)
    (store : t.mem = (patchWord s (a.physical (slot .linuxRV a.b 16)) v).mem) :
    ResidentFrame a.footprint s t ∧
    bytes a t = written (bytes a s) (slot .linuxRV a.b 16) v := by
  let dst := slot .linuxRV a.b 16
  have ok : canWrite a.b dst 8 ∧ dst.toNat + 8 ≤ 2^64 :=
    wordSlot e.geometry (d := 128) (by decide) (by decide)
  have f := resident_patchWord a.footprint s (a.physical dst) v (by
    intro i hi
    rw [← e.writeLinear _ _ ok.1 i hi]
    exact e.writesApart _ _ ok.1 i hi)
  refine ⟨⟨ctrl,fun i hi => ?_,fun i hi => ?_⟩,?_⟩
  · rw [store];exact f.ram i hi
  · rw [store];exact f.retains i hi
  · rw [show bytes a t = bytes a (patchWord s (a.physical dst) v) from bytes_mem_congr store]
    exact store_bytes (s := s) e ok.2 ok.1 v

theorem Arrived.execute (h : Arrived a k origin s cur hi lo)
    (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (value : Rd16.reference 2 hi lo = some n) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      [.nested .rd16 (.inl (wordLog a.b))] s t ∧ Back l a k origin t cur n := by
  obtain ⟨d,call,mapped,footprint,physical,cert⟩ :=
    certifyWord e z k h.frame h.pc h.sp h.arg h.cap h.out h.len h.returning
  have len : Rd16.RISCV64.available d = 2 := by
    rw [Rd16.RISCV64.available,mapped,call];exact h.len
  obtain ⟨t,route,done,ret,mem,kept⟩ := executeWord e rest k d cert mapped footprint physical
    (by rw [call];rfl) (by rw [call];rfl) (by rw [call];rfl) len (by rw [call];rfl)
  have first : mappedBytes (mapping a s) (slot .linuxRV a.b 0) 1 = hi.toBitVec := by
    rw [readByte,h.args.first]
  have second : mappedBytes (mapping a s) (slot .linuxRV a.b 1) 1 = lo.toBitVec := by
    rw [readByte,h.args.second]
  have store : t.mem = (patchWord s (a.physical (slot .linuxRV a.b 16)) (BitVec.ofNat 64 n)).mem := by
    rw [mem,Rd16.RISCV64.referenceMemory,physical,call,mapped]
    exact fieldResult (read := fun addr => mappedBytes (mapping a s) addr 1) len first second value _ _
  have saved := ret.2.2
  rw [call] at saved
  have ctrl : ControlsAgree s t := by
    intro j hj
    simp only [ScratchRegister,not_or] at hj
    obtain ⟨pc,nx,_,_,_,r10,_,_,r13,r14,_,_,_⟩ := hj
    exact (saved j pc nx r10 r13 r14).symm
  obtain ⟨f,edit⟩ := decoderStore e ctrl _ store
  have preserve {j v} (n10 : xreg j ≠ .x10) (n13 : xreg j ≠ .x13)
      (n14 : xreg j ≠ .x14) (old : HasWord s j v) : HasWord t j v := by
    have pc : xreg j ≠ .PC := by unfold xreg;split <;> decide
    have nx : xreg j ≠ .nextPC := by unfold xreg;split <;> decide
    unfold HasWord at *
    rw [saved _ pc nx n10 n13 n14]
    exact old
  have pc : t.regs.get? .PC = some (address l.actualEntry (callOffset k+4)) := by
    rw [← e.located.entry];exact done
  have status := ret.2.1
  rw [len] at status
  refine ⟨t,route,⟨pc,h.frame.trans f kept⟩,preserve (by decide) (by decide) (by decide) h.sp,
    status,?_,h.args.reply e.geometry edit⟩
  intro j v ra n10 n11 n12 n13 n14 old
  exact preserve n10 n13 n14 (h.kept ra n10 n11 n12 n14 old)

end Quic.OnClientHello.RISCV64
