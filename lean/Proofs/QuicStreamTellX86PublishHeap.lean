import Proofs.QuicStreamTellX86HeapRun
import Proofs.QuicStreamTellX86HeapUnique
import Proofs.QuicHeapFreeX86
import Proofs.QuicStreamTellHeapFacts

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)
open Quic.TPRead.Registered (readsImage)

variable {off : Nat} {h : Heap (localBytes a.b m) a.b.extent} {block : Block}

variable {es : HeapLog}

theorem heapBack (e : Loaded l a) (act : Active a s (callOffset .releaseBlock)) :
    let u := invoke a.b .releaseBlock s
    AtHeap a m slots off u → HeapDone a m slots h off u t es →
      Active a t (callOffset .releaseBlock + 5) := by
  intro u k done
  have pc := done.witness.1.2.2
  have link : resume a.b .releaseBlock = continuation (a.calls (heapSite os.profile)) := resume_eq e _
  rw [← link] at pc
  have df : t.flags.df = u.flags.df := congrArg Prod.fst done.ambient
  have sp := done.sp
  have top : t.regs.rsp = a.b.fp os.profile := by
    change t.regs.rsp = u.regs.rsp+8 at sp
    rw [sp,k.launched.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    simp
    exact BitVec.sub_add_cancel _ _
  exact ⟨done.frame,pc,top,
    (done.regs .r15 (by unfold Quic.HeapFree.X86_64.preserved;decide)).trans act.arena,
    (done.regs .r14 (by unfold Quic.HeapFree.X86_64.preserved;decide)).trans act.actions,
    (done.regs .rbp (by unfold Quic.HeapFree.X86_64.preserved;decide)).trans act.stream,
    (done.regs .rbx (by unfold Quic.HeapFree.X86_64.preserved;decide)).trans act.connection,
    done.live,df.trans act.direction,done.ambient.trans act.ambient⟩

def freeSlots (a : Invocation os) (off : Nat) :=
  (releaseSlot os.profile,BitVec.ofNat 64 off)::staged a

def heapLog (a : Invocation os) (rest : Children Cpu) (es : HeapLog) :
    List (Observation (heapChildren a rest).Log) :=
  [.step (callEvent os.profile a.b .releaseBlock),.nested .heapFree (.inl es)]

theorem publishHeap (e : Loaded l a) (z : HeapImage a) (rest : Children Cpu)
    (act : Active a s (callOffset .releaseBlock))
    (bank : Installed os.profile a.b m (bytes s.mem) (freeSlots a off))
    (arena : s.regs.rdi = a.b.arena)
    (arg : s.regs.rsi = cell os.profile a.b (releaseSlot os.profile))
    (small : off < 2^64) (pick : allocatedBlock h off = some block) :
    ∃ es t, Route engine os.profile a.b (heapChildren a rest) (heapLog a rest es) s t ∧
      Active a t (callOffset .releaseBlock + 5) ∧
      Installed os.profile a.b (freedMemory a.b h off) (bytes t.mem) (staged a) ∧
      HeapSeen (Quic.HeapFree.X86_64.registered (heapOS os)) (heapKey os.profile a.b a.calls h off) es ∧ es.length ≤ 2400 := by
  have dest : canonical (a.b.child .heapFree) = true := by
    apply (z.executable _ _).2
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by cases os <;> change 0 < 208 <;> decide)⟩
  obtain ⟨path,launched⟩ := launch .releaseBlock e act bank dest
  let u := invoke a.b .releaseBlock s
  have k : AtHeap a m (freeSlots a off) off u :=
    ⟨launched,arena,arg,List.mem_cons_self,small⟩
  obtain ⟨es,t,run,done⟩ := k.run e z pick rest
  exact ⟨es,t,(Route.block path (callScope e .releaseBlock)).append run,heapBack e act k done,
    done.bank.forget (fun _ hit => List.mem_cons_of_mem _ hit),done.seen,done.bound⟩

end Quic.StreamTell.X86_64
