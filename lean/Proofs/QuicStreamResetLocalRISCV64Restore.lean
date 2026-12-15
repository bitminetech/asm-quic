import Proofs.QuicStreamResetLocalPreserve
import Proofs.QuicStreamResetLocalRISCV64Return
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalRISCV64Entry

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {p : Buffers}


structure Restore (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) : Prop where
  sp : HasWord s 2 (frame (buffers a))
  link : wordAt (bytes a s) (slot (buffers a) 8) = (buffers a).ret
  pc : At (a := a) l s 64

theorem skipDrop (_e : Loaded l a) (ctl : Control a s) (pc : At (a := a) l s 64) :
    MemoryFrame (changed .linuxRV (buffers a)) (bytes a a.initial) (bytes a s) ∧
    Restore l a s := by
  have mem := ctl.memory.weaken (localChange .linuxRV)
  exact ⟨mem,⟨ctl.sp,ctl.link,pc⟩⟩

theorem afterDrop (e : Loaded l a) (atD : AtDrop a s)
    {input : D.Input (bytes a s) (childArgs a s)} {es : List Event}
    (cert : StreamDrop.RISCV64.Completed a.callee (childCall a s input) es t) :
    MemoryFrame (changed .linuxRV (buffers a)) (bytes a a.initial) (bytes a t) ∧
    Restore l a t := by
  let p := buffers a
  let q := p.drop .linuxRV
  let c := childCall a s input
  have coords : StreamDrop.RISCV64.buffers c = q := childCoordinates e atD
  have kept := cert.memory
  rw [coords] at kept
  have same : MemoryFrame (fun v => ¬ D.untouched .linuxRV q v) (bytes a s) (bytes a t) := kept
  have mem : MemoryFrame (changed .linuxRV p) (bytes a a.initial) (bytes a t) :=
    (atD.ctl.memory.weaken (localChange .linuxRV)).trans (same.weaken fun _ bad ok => bad ok.2)
  have g : Geometry .linuxRV p := e.geometry
  have ret := (e.link.targets e.incoming.1).2
  have abi : ProtectedFrame a.footprint s t := cert.abi.2
  refine ⟨mem,⟨?_,?_,⟨?_,atD.frame.trans abi⟩⟩⟩
  · change t.regs.get? .x2 = some (frame p)
    rw [← abi.1 .x2 (by simp [ScratchRegister])]
    exact atD.ctl.sp
  · refine Eq.trans ?_ atD.ctl.link
    apply congrArg (BitVec.ofNat 64)
    apply StreamDrop.readLE_agree
    intro j hj
    have fit := stackFit e.geometry (d := 8) (by decide)
    have hit := offset_in e.geometry.stackValid fit.1 hj
    have endFit := fit.2.2
    have nat : (slot (buffers a) 8+BitVec.ofNat 64 j).toNat = (slot (buffers a) 8).toNat+j := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [← nat]
    exact same _ (fun bad => bad (g.stackKept _ hit))
  · have pc : t.regs.get? .PC = some (continuation a.callee) := cert.abi.1
    rw [pc,ret,e.link.parent]; rfl

end Quic.StreamResetLocal.RISCV64
