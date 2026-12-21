import Proofs.QuicPacketBuildRISCV64ZeroFetch

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Zero.RISCV64 (EntryInput LoopInput setPCs advanceRegister ReadGrant Reachable needsTransfer nextInput enterTail)
open Quic.RISCV64.WordRAM (patchWord)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {q : LoopInput} {mode : Bool} {v : Address} {w : Nat}

theorem CallFrame.set (f : CallFrame a s) (v : Address) : CallFrame a (setPCs s v) :=
  (f.next v).pc v

theorem CallFrame.advance (f : CallFrame a s) (v : Address) (r : Register) (val : RegisterType r)
    (ok : ScratchRegister r) : CallFrame a (advanceRegister s v r val) :=
  ((f.next v).update r val (.inl (.inl (.inl ok)))).pc v

theorem zero_read (e : Loaded load a) (g : CallFrame a t) (ok : canRead a.b v w)
    (eq : mappedBytes (mapping a t) v w = mappedBytes (mapping a s) v w) :
    ReadGrant (mapping a s) t v w := by
  obtain ⟨tr,rd,plain,_⟩ := e.reads t g.platform v w ok
  obtain ⟨bits,mode,st,zero,trans⟩ := e.translation t g.platform.regs
  exact ⟨plain,⟨bits,st,zero⟩,(e.live _ g.platform).2.2.2.1,⟨mode,trans⟩,
    ⟨a.physical v,tr,by rw [← eq];exact rd⟩⟩

theorem zero_ready (e : Loaded load a) (z : ZeroImage a) (k : AtZero a s) :
    Quic.Zero.RISCV64.EntryReady (zeroInput a s).call (mapping a s) := by
  let d := (zeroInput a s).call
  have start : CallFrame a d.state := k.frame
  have loaded : CallFrame a (d.loaded (mapping a s)) :=
    start.advance _ _ _ (by simp [ScratchRegister])
  have align := e.geometry.cellAlign (d := countSlot .linuxRV) (by decide) (by decide)
  refine ⟨k.destination,k.size,align,?_,?_,?_⟩
  · exact zero_read e (start.next _) ⟨by decide,align,.inr (.inr (.inr (countArea e.geometry)))⟩ rfl
  · have pc : s.regs.get? .PC = some (address (a.b.child .clear) 0) := by
      rw [k.pc,address];simp
    have h := zero_live e z start start (off := 0) (by decide) pc
    rw [show address (a.b.child .clear) 0 = (a.b.child .clear) by simp [address]] at h
    exact h
  · exact zero_live e z start loaded (off := 2) (by decide) (read_put _ _ _)

end Quic.PacketBuild.RISCV64
