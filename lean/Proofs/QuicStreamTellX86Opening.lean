import Proofs.QuicStreamTellX86Decision
import Proofs.QuicStreamTellX86OpenGate
import Proofs.QuicStreamTellUnchanged
import Proofs.QuicStreamTellX86Deferred

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}
variable {m : Bytes} {mode : OpenMode}

def zeroLog (b : Buffers) : List Event :=
  [⟨b.entry+1125,2,[]⟩]

theorem zeroScope (e : Loaded l a) : Scoped os.profile a.b (zeroLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1125)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


def finishZeroLog (p : Profile) (b : Buffers) :=
  zeroLog b ++ (publishLog p b ++ restoreLog p b)

theorem throughZero (e : Loaded l a) (c : Children Cpu)
    (act : Active a s 1125) (bank : Installed os.profile a.b m (bytes s.mem) (staged a)) :
    ∃ t, Route engine os.profile a.b c ((finishZeroLog os.profile a.b).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧ Unchanged os.profile a.b m (bytes t.mem) := by
  have pc : s.rip = a.b.entry+1125 := act.pc
  have path := at_inst1125 (s := s) e act.frame act.live pc
  let u := inst1125 s
  change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s u at path
  rw [pc] at path
  have next : u.rip = a.b.entry+1127 := by
    change s.rip+2 = _
    rw [pc,BitVec.add_assoc];rfl
  have ready : AtReturn a u 0 := by
    refine ⟨act.frame,act.live,next,act.sp,act.ambient,bank.value 0 _ (by simp [staged]),rfl,?_⟩
    exact ⟨fun i v mem => bank.value i v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))⟩
  obtain ⟨t,last,regs,code,out⟩ := throughReturn e ready c
  refine ⟨t,?_,regs,code,bank.zero out⟩
  rw [finishZeroLog,List.map_append]
  exact (Route.block path (zeroScope e)).append last

def openingLog (p : Profile) (b : Buffers) (mode : OpenMode) : List Event :=
  (firstEvent b :: initLog p b) ++
    (prepareLog p b ++ (if mode = .assigned then assignedLog b else peerLog b))

theorem openingGate (e : Loaded l a) (c : Children Cpu)
    (h : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) mode) (ok : Opening mode) :
    ∃ t, Route engine os.profile a.b c ((openingLog os.profile a.b mode).map Observation.step) a.initial t ∧
      Active a t (roomStart .opened) ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (staged a) := by
  rw [openingLog,List.map_append,List.map_cons]
  rcases ok with rfl|rfl
  · rw [if_pos rfl]
    obtain ⟨s,t,beg,body,bank,act⟩ := assignedGate e c h
    exact ⟨t,beg.append (.block body ((prepareScope e).append (assignedScope e))),act,bank⟩
  · rw [if_neg (by decide)]
    obtain ⟨s,t,beg,body,bank,act⟩ := peerGate e c h
    exact ⟨t,beg.append (.block body ((prepareScope e).append (peerScope e))),act,bank⟩

theorem openingDecision (e : Loaded l a) (image : RoomImage a) (rest : Children Cpu)
    (h : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) mode) (ok : Opening mode) :
    ∃ log t, Route engine os.profile a.b (roomChildren a rest)
        (((openingLog os.profile a.b mode).map Observation.step) ++ decisionLog a .opened rest log) a.initial t ∧
      Active a t (checkedPC .opened (room (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue))) ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (staged a) ∧ CheckedRoom a .opened log := by
  obtain ⟨input⟩ := e.fields
  obtain ⟨s,pre,act,bank⟩ := openingGate e (roomChildren a rest) h ok
  obtain ⟨log,t,dec,ready,after,_,_,_,seen⟩ := checkRoom e image rest act (input.source e.geometry) bank
    (by cases os <;> exact List.mem_cons_self)
    (by cases os <;> simp [staged,initialSlots,saved,sharedOffset] <;> decide)
  exact ⟨log,t,pre.append dec,ready,after,seen⟩

end Quic.StreamTell.X86_64
