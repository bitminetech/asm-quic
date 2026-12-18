import Proofs.QuicSegmentAddX86AllocGrant
import Proofs.QuicSegmentAddX86Calls
import Proofs.QuicHistoryReserveX86Allocate

namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc.Registered (outputBytes)
open Quic.HeapAlloc.Registered (route_valid record route decision packed)

def allocEvents (os : OS) (b : Buffers) (g : Gap) (info : ChoiceInfo) :=
  record false (b.allocBuffers os.profile) (decision (info.key (b.allocBuffers os.profile) g.requested) info.pick)

structure Allocated (u : Bytes) (g : Gap) (a : Invocation os) (s t : Cpu) : Prop where
  witness : allocationWitness a s t (allocEvents os a.b g (choiceInfo u g.requested))
  bound : (allocEvents os a.b g (choiceInfo u g.requested)).length ≤ 1400
  memory : bytes t.mem = outputBytes (bytes s.mem) (a.b.allocBuffers os.profile)
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp + 8
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  regs : ∀ r, Quic.HeapAlloc.X86_64.preserved r → t.regs.get r = s.regs.get r

variable {u : Bytes} {g : Gap}

theorem allocate (e : Loaded load a) (k : AllocReady a s) (staged : Staged os.profile a.b (bytes s.mem) u g) :
    ∃ t, Allocated u g a s t := by
  have entry := alloc_entry e k staged
  have args := alloc_args e k
  obtain ⟨key,which⟩ := staged.key
  let d := allocInvocation a s
  let l := a.calls.alloc
  let b := Quic.HeapAlloc.X86_64.buffers l.actualEntry d
  let m := bytes s.mem
  have bp : b = a.b.allocBuffers os.profile := args
  have eq : Quic.HeapAlloc.X86_64.buffers a.b.alloc d = a.b.allocBuffers os.profile := by
    rw [e.located.alloc]; exact args
  have grant : Quic.HeapAlloc.X86_64.LoadedEntry (heapLoad os a.calls.alloc) d := by
    cases os <;> exact entry
  obtain ⟨heap⟩ := entry.heap
  obtain ⟨t,run,ret,_,stack,ms,saved,mem⟩ :=
    (Quic.HeapAlloc.X86_64.simulation entry).exec (route_valid heap).1 (s := s) ⟨rfl,rfl⟩
  change Quic.HeapAlloc.X86_64.Steps l.actualEntry (record false b (route m b)) s t at run
  have v : (Region.mk l.actualEntry Quic.HeapAlloc.X86_64.image.length).Valid :=
    entry.leases.valid _ (by simp [Quic.HeapAlloc.X86_64.buffers,l])
  obtain ⟨scope,length⟩ := Quic.HistoryReserve.Registered.AllocTrace.scope (rv := false) heap entry.leases (Quic.HistoryReserve.X86_64.allocScope v run)
  have trace : record false b (route m b) = allocEvents os a.b g (choiceInfo u g.requested) := by
    unfold route packed
    rw [bp,key,which]
    rfl
  change bytes t.mem = outputBytes m b at mem
  rw [bp] at mem
  have pc := ret.trans (Quic.HeapAlloc.X86_64.continuation entry)
  have amb := Quic.HistoryReserve.X86_64.allocAmbient (p := b) run entry.image entry.leases scope
  refine ⟨t,⟨⟨d,rfl,eq,grant,?_,pc⟩,?_,mem,ms,stack,amb,saved⟩⟩
  · rw [← trace,e.located.alloc]; exact run
  · rw [← trace]; exact length

theorem Allocated.path (e : Loaded load a) (k : AllocReady a s) (h : Allocated u g a s t) :
    Route engine os.profile a.b (children a) [.alloc (allocEvents os a.b g (choiceInfo u g.requested))] s t :=
  alloc_route e.geometry (return_sites e.link e.located e.incoming.1)
    (congrArg some k.pc) h.witness

end Quic.SegmentAdd.X86_64
