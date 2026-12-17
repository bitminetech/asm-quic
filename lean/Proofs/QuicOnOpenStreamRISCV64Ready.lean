import Proofs.QuicOnOpenStreamRISCV64Call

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

abbrev Held := fun (a : Invocation) => Control a

structure LookupReady (a : Invocation) (s : RAMMachine) : Prop where
  held : Held a (original a) s
  pc : s.regs.get? .PC = some a.b.lookup
  link : s.regs.get? .x1 = some (a.b.entry + 40)
  state : HasWord s 10 (a.b.state)
  handle : HasWord s 11 (a.b.event + 16)
  output : HasWord s 12 (frameBase a.b + 80)

def connLog (p : Buffers) : List Event :=
  [⟨p.entry + 36, 4, []⟩]

theorem enter_lookup (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 36))
    (state : HasWord s 10 (a.b.state)) (handle : HasWord s 11 (a.b.event + 16))
    (output : HasWord s 12 (frameBase a.b + 80)) :
    ∃ t, Runs a (connLog a.b) s t ∧ LookupReady a t := by
  let t := callStep load.actualEntry 36 a.b.lookup s
  obtain ⟨run,dest,frame,link⟩ := one_call e (c.atPC e pc) (by decide) rfl
    (-38660) rfl _ (conn_target e) (conn_aligned e)
  refine ⟨t,?_,⟨c.frame.mem frame rfl,c.view,c.spill,c.sp.callKeep (by decide),
    c.state.callKeep (by decide),c.actions.callKeep (by decide),c.event.callKeep (by decide)⟩,
    dest,link,state.callKeep (by decide),handle.callKeep (by decide),output.callKeep (by decide)⟩
  simp only [observe,e.width] at run
  rw [connLog,e.located.entry]
  exact run

def entryLog (b : Buffers) := pushLog b ++ connectLog b ++ connLog b

theorem to_lookup (e : Loaded load a) :
    ∃ t, Runs a (entryLog a.b) a.initial t ∧ LookupReady a t := by
  obtain ⟨s,push,f⟩ := push_all e
  obtain ⟨u,setup,c,pc,state,handle,output⟩ := connect e f
  obtain ⟨t,call,ready⟩ := enter_lookup e c pc state handle output
  exact ⟨t,(push.append setup).append call,ready⟩

end Quic.OnOpenStream.RISCV64
