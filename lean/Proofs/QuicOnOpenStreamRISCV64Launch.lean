import Proofs.QuicOnOpenStreamRISCV64Stage

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure CreationReady (a : Invocation) (s : RAMMachine) : Prop where
  held : Held a (original a) s
  staged : Staged .linuxRV a.b a.x (bytes a s)
  pc : s.regs.get? .PC = some a.b.create
  link : s.regs.get? .x1 = some (a.b.entry + 76)
  state : HasWord s 10 (a.b.state)
  request : HasWord s 11 (a.b.request .linuxRV)
  nine : HasWord s 9 (a.b.state + a.x.offset)

def createLog (p : Buffers) : List Event :=
  [⟨p.entry + 72, 4, []⟩]

theorem create_scope (e : Loaded load a) : Scoped .linuxRV a.b (createLog a.b) := by
  have size : (a.b.code .linuxRV).size = 160 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem enter_create (e : Loaded load a) (c : Control a (original a) s)
    (staged : Staged .linuxRV a.b a.x (bytes a s))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 72))
    (state : HasWord s 10 (a.b.state)) (request : HasWord s 11 (a.b.request .linuxRV)) (nine : HasWord s 9 (a.b.state + a.x.offset)) :
    ∃ t, Runs a (createLog a.b) s t ∧ CreationReady a t := by
  let t := callStep load.actualEntry 72 a.b.create s
  obtain ⟨run,dest,frame,link⟩ := one_call e (c.atPC e pc) (by decide) rfl
    (-712) rfl _ (create_target e) (create_aligned e)
  refine ⟨t,?_,⟨c.frame.mem frame rfl,c.view,c.spill,c.sp.callKeep (by decide),
    c.state.callKeep (by decide),c.actions.callKeep (by decide),c.event.callKeep (by decide)⟩,
    staged,dest,link,state.callKeep (by decide),request.callKeep (by decide),
    nine.callKeep (by decide)⟩
  simp only [observe,e.width] at run
  rw [createLog,e.located.entry]
  exact run

theorem creation_launch (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 58))
    (first : wordAt (bytes a s) (a.b.request .linuxRV) = a.x.offset) (nine : HasWord s 9 (a.b.state + a.x.offset)) :
    ∃ t, Runs a (stageLog a.b ++ createLog a.b) s t ∧ CreationReady a t := by
  obtain ⟨u,path,ctl,staged,atCall,state,request,n⟩ := stage_request e c pc nine first
  obtain ⟨t,run,ready⟩ := enter_create e ctl staged atCall state request n
  exact ⟨t,path.append run,ready⟩

end Quic.OnOpenStream.RISCV64
