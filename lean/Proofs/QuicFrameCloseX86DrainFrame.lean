import Proofs.QuicFrameCloseX86DrainPlan

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem ambientSaved (eq : Quic.PTOPeriodUncapped.X86_64.ambient t = Quic.PTOPeriodUncapped.X86_64.ambient s) :
    Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
  simp only [Quic.PTOPeriodUncapped.X86_64.ambient,Prod.mk.injEq] at eq
  simp only [Quic.HeapFree.X86_64.ambient,Prod.mk.injEq]
  exact ⟨eq.2.2.2.2.2,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1⟩

theorem drainFrame (e : Loaded load a) (h : DrainReady a s)
    {code : Address} (ok : peerCode a.b.app (packetBytes a.b (original a)) = some code)
    (value : wordAt (bytes s.mem) (a.b.peer os.profile) = code)
    {es} (w : drainWitness a s t es) :
    Control a (after a.b (original a)) t ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 84 ∧
      t.regs.rax = 0 := by
  have c := h.held
  have inputs := drainInputs e h value
  obtain ⟨xs,plan,matchStores⟩ := memoryPlan e h inputs
  have mem : t.mem = Quic.ConnDrain.X86_64.expectedMemory s.rip s := w.2.1.2.2.1
  rw [plan] at mem
  obtain ⟨stable,bytesEq⟩ := storeFold e matchStores.safe s.mem
  have stored : bytes t.mem = applyWords (bytes s.mem) xs := by rw [mem];exact bytesEq
  have frame : Framed a t := by
    apply c.frame.extend
    rw [mem]
    exact stable
  have abi : Quic.ConnDrain.X86_64.Abi (drainState a s) (drainState a t) := w.2.1.2.2.2
  obtain ⟨⟨live,keep,ambient⟩,pc,status,sp⟩ := abi
  have pc' : t.rip = a.b.entry + 84 := by
    change t.rip = s.mem.readSize .q s.regs.rsp at pc
    rw [pc,h.sp,h.link]
  have stack : t.regs.rsp = frameBase a.b := by
    change t.regs.rsp = s.regs.rsp + 8 at sp
    rw [sp,h.sp,BitVec.sub_add_cancel]
  change Quic.PTOPeriodUncapped.X86_64.nonvolatile t =
    Quic.PTOPeriodUncapped.X86_64.nonvolatile s at keep
  simp only [Quic.PTOPeriodUncapped.X86_64.nonvolatile,Prod.mk.injEq] at keep
  refine ⟨⟨frame,?_,?_,live,(ambientSaved (s := s) (t := t) ambient).trans c.ambient,
    ⟨keep.2.2.2.2.1.trans c.reserved.1,keep.2.2.2.2.2.trans c.reserved.2⟩,
    stack,keep.1.trans c.state,keep.2.1.trans c.now,keep.2.2.1.trans c.request⟩,pc',status⟩
  · rw [stored,afterAccepted ok]
    exact matchStores.agrees _ _ c.view
  · rw [stored]
    exact storeSpill e h matchStores.safe

end Quic.FrameClose.X86_64
