import Proofs.QuicFrameAckRISCV64SpaceRun
import Proofs.QuicFrameAckRISCV64SingleGrant
noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.TPRead (copy_size)
open Quic.TPRead.Registered (Before before_append before_cons before_nil before_flatMap before_site count)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open Quic.Vget (TraceEvent)

open Quic.TPRead (Stores window)
open Quic.TPRead.Registered (count_eq readsImage)

open Quic.TPRead (scratch_width)
open Quic.TPRead.Registered (decodedStatus decodedMemory decoderStatus decoderMemory)
open Quic.RISCV64.WordRAM

theorem SingleReady.log (h : SingleReady a s wire) (d : SingleConfig) :
    Quic.Vget.RISCV64.expectedTrace (singleContext a s d) = varintLog a.b wire := by
  have size : Quic.Vget.RISCV64.available (singleContext a s d) = count wire := h.size
  have data : Stores (Quic.Vget.RISCV64.readByte (singleContext a s d))
      (singleContext a s d).input (window wire) := h.data
  have width := scratch_width data (size ▸ count_eq wire : (Quic.Vget.RISCV64.available (singleContext a s d)).toNat = (window wire).length)
  rw [Quic.Vget.RISCV64.expectedTrace,Quic.Vget.RISCV64.selectedWidth,width,size]
  rfl

theorem SingleReady.execute (h : SingleReady a s wire) (e : Loaded l a)
    (z : SingleGrant a) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
      [.nested .single (.inr (.inr (.inl (varintLog a.b wire))))] s t ∧
      (varintLog a.b wire).length ≤ 67 ∧
      t.regs.get? .PC = some (resume a.b .first) ∧ ∃ d, Quic.Vget.RISCV64.NormalReturn (singleContext a s d) t ∧
      t.mem = Quic.Vget.RISCV64.referenceMemory (singleContext a s d) ∧ RetainsRegs s t := by
  obtain ⟨d,cert⟩ := h.certify e z
  have entry := cert.core
  obtain ⟨t,fetch,mem,ret,bound,present⟩ := Quic.Vget.RISCV64.runWithRegisters _ entry
  rw [h.log d] at fetch bound
  have run : Quic.Vget.RISCV64.Fetched (a.b.child .single) s (varintLog a.b wire) t := fetch
  have done : t.regs.get? .PC = some (resume a.b .first) := ret.1
  have before := beforeReturn e wire
  have jump : singleReturn a s t := by
    exact ⟨_,h.returning,_,run,before,done⟩
  have unique : ∀ u, singleReturn a s u → t = u := by
    rintro u ⟨dest,ra,log,steps,away,exit⟩
    have eq := Option.some.inj (ra.symm.trans h.returning)
    subst dest
    exact firstUnique run steps before away done exit
  have witness : singleWitness a s t (varintLog a.b wire) := by
    have kind : (callSite (leafCall .linuxRV)).kind = .single := by rfl
    exact ⟨leafCall .linuxRV,kind,singleContext a s d,rfl,rfl,rfl,rfl,cert,(h.log d).symm,fetch,ret,mem,bound⟩
  exact ⟨t,.call .single (Call.first.present .linuxRV) h.pc jump witness unique,Nat.le_trans bound (by decide),done,d,ret,mem,present⟩

theorem SingleReady.result (h : SingleReady a s wire) {d : SingleConfig}

    (ret : Quic.Vget.RISCV64.NormalReturn (singleContext a s d) t) (mem : t.mem = Quic.Vget.RISCV64.referenceMemory (singleContext a s d)) :
    t.regs.get? .x10 = some (decodedStatus wire) ∧
    t.mem = decodedMemory wire s.mem (fun w v =>
      let ptr := a.physical (arg .linuxRV a.b 16)
      (patchWord (patchWord s ptr w) (relativeAddress ptr 8) v).mem) := by
  have size : Quic.Vget.RISCV64.available (singleContext a s d) = count wire := h.size
  have data : Stores (Quic.Vget.RISCV64.readByte (singleContext a s d))
      (singleContext a s d).input (window wire) := h.data
  constructor
  · rw [ret.2.1,decoderStatus data size]
  · rw [mem,Quic.Vget.RISCV64.referenceMemory,decoderMemory data size]
    rfl

end Quic.FrameAck.RISCV64
