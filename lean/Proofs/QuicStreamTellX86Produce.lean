import Proofs.QuicStreamTellX86Loop
import Proofs.QuicStreamTellX86Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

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

variable {initial : Bytes} {start : Nat} {rest : Children Cpu}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

def lateCalls (a : Invocation os) (inner : Load os.profile) (rest : Children Cpu) (f : Late)
    (count : Nat) (rs : RoomLog) (ys : StreamLog) : List (Observation (noticeChildren a inner rest).Log) :=
  decisionLog a f.site (actionChildren a (bothChildren a inner rest)) rs ++
    (injectLog (β := (noticeChildren a inner rest).Log) Sum.inr
      (allocateLog a f.site (bothChildren a inner rest) count f.size) ++
    injectLog (β := (noticeChildren a inner rest).Log) (fun x => Sum.inr (Sum.inr x))
      (streamLog a inner f.site (connChildren a rest) ys))

structure LateSeen (a : Invocation os) (inner : Load os.profile) (f : Late) (count : Nat)
    (rs : RoomLog) (ys : StreamLog) : Prop where
  checked : CheckedRoom a f.site rs
  action : (actionTrace a f.site.index count f.size).length ≤ 19+4*(f.size/8-2)
  length : ys.length ≤ 31
  trace : ∃ u v, StreamRun a inner f.site.index (actionRecord a.b count+16) u v ys

theorem lateRoom (e : Loaded l a) (z : RoomImage a) (rest : Children Cpu) (f : Late)
    (act : Active a s (roomStart f.site))
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (source : RoomSource a.b m q state)
    (reserve : q.reserve = (readRequest a.b (bytes a.initial.mem)).reserve) :
    ∃ rs t, Route engine os.profile a.b (roomChildren a rest) (decisionLog a f.site rest rs) s t ∧
      Active a t (if room q state < f.size then 1125 else tagPC f.site) ∧
      Installed os.profile a.b m (bytes t.mem) (staged a) ∧ CheckedRoom a f.site rs := by
  obtain ⟨rs,t,path,next,stored,_,_,_,seen⟩ := checkRoom e z rest act source bank
      (by rw [reserve];cases os <;> exact List.mem_cons_self)
      (by cases os <;> simp [staged,initialSlots,saved,sharedOffset] <;> decide)
  rw [checkedPC,show requiredSpace f.site = f.size by cases f <;> rfl,
    show roomFitsPC f.site = tagPC f.site by cases f <;> rfl] at next
  exact ⟨rs,t,path,next,stored,seen⟩

theorem produce (e : Loaded l a) (z : NoticeImages a inner) (rest : Children Cpu) (f : Late)
    (act : Active a s (roomStart f.site))
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (reserve : q.reserve = (readRequest a.b (bytes a.initial.mem)).reserve)
    (fits : f.size ≤ room q state) :
    ∃ rs ys t, Route engine os.profile a.b (noticeChildren a inner rest)
        (lateCalls a inner rest f state.count rs ys) s t ∧
      Active a t (callOffset f.site.handleCall + 5) ∧
      Installed os.profile a.b (f.header a.b m q state.count) (bytes t.mem) (staged a) ∧
      HeadReg t (actionRecord a.b state.count) ∧ LateSeen a inner f state.count rs ys := by
  obtain ⟨rs,u,first,active,atU,checked⟩ := lateRoom e z.room (actionChildren a (bothChildren a inner rest))
    f act bank ok.list.source reserve
  rw [if_neg (Nat.not_lt.mpr fits)] at active
  have g := e.geometry
  have ready := f.ready ok.list fits
  have space : ActionSpace os.profile (staged a) := by
    cases os <;> simp [ActionSpace,staged,initialSlots,saved,actionArg,actionOut,sharedOffset] <;> decide
  obtain ⟨v,alloc,next,ptr,held,bound,_⟩ := allocateNotice (j := f.site) e z.action
    (bothChildren a inner rest) active atU space ready (by cases f <;> rfl) (by cases f <;> intro bad <;> cases bad)
  have raw : HeadReg v (actionRecord a.b state.count) := by cases f <;> exact ptr
  rw [show pickedSlots f.site (actionRecord a.b state.count) (staged a) = staged a by cases f <;> rfl] at held
  obtain ⟨dst,aligned⟩ := ready.record g
  obtain ⟨field,al⟩ := recordField (d := 16) g dst aligned (by cases f <;> decide) (by decide)
  obtain ⟨ys,t,store,done,installed,len,seen,keeps,_⟩ := publishStream (j := f.site) e z.stream
    (connChildren a rest) next ptr ((ok.handles g).post g) held field al
  obtain ⟨w,witness⟩ := seen
  have tag : tagWord f.site = f.kind := by cases f <;> rfl
  rw [tag] at installed
  exact ⟨rs,ys,t,first.append ((includeAllocation _ alloc).append (includeStream _ store)),
    done,installed,keeps.trans raw,checked,bound,len,w,t,witness⟩

end Quic.StreamTell.X86_64
