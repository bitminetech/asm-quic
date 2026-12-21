import Proofs.QuicFrameAckX86Prepare
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86FirstSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def firstStageLog (os : OS) (b : Buffers) (cur : Address) (wire : Wire) : List Event :=
  firstPrepareLog os b ++
    (copyLog (byteLog .first os.profile b cur) 0 (window .first wire).length ++ firstArgumentsLog os b)

theorem firstStage (e : Loaded l a) {q : Input} {u0 : Cpu} {cur last : Address}
    {m : Bytes} {wire : Wire} {xs ys : Slots} (c : Children Cpu)
    (seg : Segment a.b m cur last wire) (ne : wire.length ≠ 0)
    (act : Active a q u0 227)
    (bank : Working os.profile a.b m (bytes u0.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 88 ≤ j ∨ j+8 ≤ 32)
    (cursor : u0.regs.rdi = cur) (stop : u0.regs.rsi = last) :
    ∃ t, Route engine os.profile a.b c ((firstStageLog os a.b cur wire).map Observation.step) u0 t ∧
      Active a q t 295 ∧
      Working os.profile a.b m (bytes t.mem) ((40,clipped .first wire)::((72,last)::(64,cur)::xs)) ys ∧
      TPRead.Stores (byte (bytes t.mem)) (a.b.slot os.profile) (window .first wire) ∧
      t.regs.rdi = a.b.slot os.profile ∧
      t.regs.rsi = arg os.profile a.b 8 ∧
      t.regs.rdx = arg os.profile a.b 16 ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  obtain ⟨u,path,ready,words,src,len,ix,p0,p1⟩ :=
    firstPrepare e seg act bank away cursor stop
  have spare : ∀ j ∈ ((40,clipped .first wire)::((72,last)::(64,cur)::xs)).map Prod.fst,
      sharedOffset os.profile + capacity .first ≤ j ∨ j+8 ≤ sharedOffset os.profile := by
    intro j hj
    rw [show sharedOffset os.profile = 32 by cases os <;> rfl,capacity]
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|rfl|rfl|hj
    all_goals first | decide | have := away j hj; omega
  obtain ⟨v,copy,after,bank',data,c0,c1⟩ :=
    copyBytes .first e c seg (window_pos _ ne) ready words spare src len ix
  obtain ⟨t,setup,done,same,buf,num,out,a0,a1⟩ :=
    firstArguments e after
  rw [firstStageLog,List.map_append,List.map_append]
  refine ⟨t,(Route.block path (firstPrepareScope e)).append
    (copy.append (.block setup (firstArgumentsScope e))),done,?_,?_,buf,num,out,
    a0.trans (c0.trans p0),
    a1.trans (c1.trans p1)⟩
  · rw [same];exact bank'
  · rw [same];exact data

def extraStageLog (os : OS) (b : Buffers) (cur : Address) (wire : Wire) : List Event :=
  extraPrepareLog os b ++
    (copyLog (byteLog .extra os.profile b cur) 0 (window .extra wire).length ++ extraArgumentsLog os b)

theorem extraStage (e : Loaded l a) {q : Input} {u0 : Cpu} {cur last : Address}
    {m : Bytes} {wire : Wire} {xs ys : Slots} (c : Children Cpu)
    (seg : Segment a.b m cur last wire) (ne : wire.length ≠ 0)
    (act : Active a q u0 413)
    (bank : Working os.profile a.b m (bytes u0.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 88 ≤ j ∨ j+8 ≤ 32)
    (cursor : u0.regs.rdi = cur) (stop : u0.regs.rsi = last) :
    ∃ t, Route engine os.profile a.b c ((extraStageLog os a.b cur wire).map Observation.step) u0 t ∧
      Active a q t 476 ∧
      Working os.profile a.b m (bytes t.mem) ((48,clipped .extra wire)::((80,cur)::xs)) ys ∧
      TPRead.Stores (byte (bytes t.mem)) (a.b.slot os.profile) (window .extra wire) ∧
      t.regs.rdi = a.b.slot os.profile ∧
      t.regs.rsi = arg os.profile a.b 16 ∧
      t.regs.rdx = arg os.profile a.b 24 ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  obtain ⟨u,path,ready,words,src,len,ix,p0,p1⟩ :=
    extraPrepare e seg act bank away cursor stop
  have spare : ∀ j ∈ ((48,clipped .extra wire)::((80,cur)::xs)).map Prod.fst,
      sharedOffset os.profile + capacity .extra ≤ j ∨ j+8 ≤ sharedOffset os.profile := by
    intro j hj
    rw [show sharedOffset os.profile = 32 by cases os <;> rfl,capacity]
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|rfl|hj
    all_goals first | decide | have := away j hj; omega
  obtain ⟨v,copy,after,bank',data,c0,c1⟩ :=
    copyBytes .extra e c seg (window_pos _ ne) ready words spare src len ix
  obtain ⟨t,setup,done,same,buf,num,out,a0,a1⟩ :=
    extraArguments e after
  rw [extraStageLog,List.map_append,List.map_append]
  refine ⟨t,(Route.block path (extraPrepareScope e)).append
    (copy.append (.block setup (extraArgumentsScope e))),done,?_,?_,buf,num,out,
    a0.trans (c0.trans p0),
    a1.trans (c1.trans p1)⟩
  · rw [same];exact bank'
  · rw [same];exact data

end Quic.FrameAck.X86_64
