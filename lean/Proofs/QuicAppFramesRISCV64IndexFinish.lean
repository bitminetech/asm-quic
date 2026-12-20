import Proofs.QuicAppFramesRISCV64IndexRun
import Proofs.QuicAppFramesRISCV64IndexSetup
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}

variable {x : Slot} {m : Bytes} {n : Nat} {t : RAMMachine}

theorem BeforeLookup.back (pre : BeforeLookup l a m n x s) (e : Loaded l a) :
    let u := callStep l.actualEntry (callOffset Call.lookup) (a.b.child Call.lookup.kind) s
    AtLookup a m x u → IndexResult x a u t → Active l a t 662 n ∧
      Installed .linuxRV a.b m (bytes a t) ((184,BitVec.ofNat 64 (a.b.streamOffset x.index)) :: dataSlots a) := by
  intro u h done
  have act := pre.active
  have g := e.geometry
  have addr : indexOutput .linuxRV a.b = cell .linuxRV a.b 184 := by
    rfl
  have wr := show writes .linuxRV a.b (indexOutput .linuxRV a.b) 8 from .inr (.inr (.inr (.inr (indexOut g))))
  have ok : canWrite a.b (indexOutput .linuxRV a.b) 8 :=
    ⟨by decide,indexOutAlign g,wr⟩
  have memory : t.mem = (patch u (a.physical (indexOutput .linuxRV a.b)) 8
      (BitVec.ofNat 64 (a.b.streamOffset x.index))).mem := done.memory
  have resident := patch_frame e u _ _ (BitVec.ofNat 64 (a.b.streamOffset x.index)) ok
  have returned : ResidentFrame a.footprint u t := by
    refine ⟨?_,?_,?_⟩
    · intro q away
      symm
      apply done.kept <;> intro eq <;> subst q <;> apply away <;> simp [ScratchRegister]
    · intro i hi
      rw [memory];exact resident.2 i hi
    · intro i hi
      rw [memory];exact resident.retains i hi
  have frame := h.frame.trans returned done.present
  have mem : bytes a t = written (bytes a u) (indexOutput .linuxRV a.b)
      (BitVec.ofNat 64 (a.b.streamOffset x.index)) := by
    rw [bytes_mem_congr memory]
    exact store_bytes e (g.writeValid wr) ok _
  have pc : t.regs.get? .PC = some (address l.actualEntry 662) := by
    rw [address,← e.located.entry]
    exact done.pc
  have keep (i : Nat) (v : Address) (src : HasWord u i v)
      (ok : xreg i ≠ .PC ∧ xreg i ≠ .nextPC ∧ xreg i ≠ .x10 ∧ xreg i ≠ .x13 ∧
        xreg i ≠ .x14 ∧ xreg i ≠ .x15) : HasWord t i v := by
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := ok
    unfold HasWord at *
    rw [done.kept _ h0 h1 h2 h3 h4 h5]
    exact src
  rw [addr] at mem
  have bank := h.bank.tail.push (i := 184) (w := BitVec.ofNat 64 (a.b.streamOffset x.index)) g
      (by decide) (by decide) (by simp [dataSlots,saved]) mem
  have top : HasWord t 2 (a.b.fp .linuxRV) := by
    have eq := keep _ _ h.sp (by decide)
    rw [childSP,show Quic.Put24.Contract.Profile.linuxRV.stack = 0 from rfl] at eq
    simpa using eq
  exact ⟨⟨⟨pc,frame⟩,top,keep _ _ (act.arena.callKeep (by decide)) (by decide),
    keep _ _ (act.packet.callKeep (by decide)) (by decide),
    keep _ _ (act.connection.callKeep (by decide)) (by decide),
    keep _ _ (act.cursor.callKeep (by decide)) (by decide),
    keep _ _ (act.limit.callKeep (by decide)) (by decide),
    keep _ _ (act.report.callKeep (by decide)) (by decide),
    keep _ _ (act.space.callKeep (by decide)) (by decide),
    keep _ _ (act.start.callKeep (by decide)) (by decide)⟩,bank⟩

end Quic.AppFrames.RISCV64
