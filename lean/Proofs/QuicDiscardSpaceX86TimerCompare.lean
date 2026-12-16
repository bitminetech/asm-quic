import Proofs.QuicDiscardSpaceX86TimerPublic
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


variable {b : Invocation os} {l' : Load os.profile} {z : Deployment l a} {z' : Deployment l' b}

set_option maxHeartbeats 500000
variable {d : Children l} {d' : Children l'}

theorem timer_index (a : Invocation os) :
    connIndex (bytes a.initial.mem) (buffers a) = (req a).connection := by
  unfold connIndex req
  simp only [DropSpaceRecords.decode]

theorem config_pair {m n : Bytes} (left : TimerStart a s) (right : TimerStart b t)
    (e : Loaded l a) (e' : Loaded l' b) (u : TimerPlacement d) (u' : TimerPlacement d')
    (v : View (buffers a) (arena a s) m) (v' : View (buffers b) (arena b t) n)
    (eq : req a = req b) (same : TimerAgrees (req a) m n) :
    SetLossTimer.RFC9002.X86_64.originalInputs (timerCall left e u).cpu =
    SetLossTimer.RFC9002.X86_64.originalInputs (timerCall right e' u').cpu := by
  refine (left.config e u v).trans (Eq.trans ?_ (right.config e' u' v').symm)
  rw [timer_index,timer_index,← eq]
  exact same.config (timer_limit e)

theorem timer_read_pair {m n : Bytes} (left : TimerStart a s) (right : TimerStart b t)
    (e : Loaded l a) (e' : Loaded l' b)
    (v : View (buffers a) (arena a s) m) (v' : View (buffers b) (arena b t) n)
    (eq : req a = req b) (same : TimerAgrees (req a) m n)
    (conn : s.regs.rdi = t.regs.rdi) (clock : s.regs.rsi = t.regs.rsi) :
    ∀ p ∈ s.regs.rsi :: SetLossTimer.RFC9002.readSlots s.regs.rdi,
      s.mem.readSize .q p = t.mem.readSize .q p := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|slot
  · refine (timer_clock_read left e v).trans (Eq.trans (congrArg (BitVec.ofNat 64) same.clock) ?_)
    rw [clock]
    exact (timer_clock_read right e' v').symm
  · rw [timer_slots] at slot
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp slot
    refine (timer_register_reads left e v i hi).trans
      (Eq.trans (congrArg (BitVec.ofNat 64) (same.fields i hi)) ?_)
    rw [conn,eq]
    exact (timer_register_reads right e' v' i hi).symm

theorem TimerShown.unique {es fs : List TimerEvent} (le : Ready l a z) (re : Ready l' b z')
    (same : Agrees a.input b.input) (live : repeated a = false)
    (left : TimerShown a z es) (right : TimerShown b z' fs) : es = fs := by
  obtain ⟨s,y,h,e,m,source,v,r⟩ := left
  obtain ⟨t,y',g,e',n,target,v',r'⟩ := right
  have eq : req a = req b := same.request
  have frameEq : buffers a = buffers b := same.buffers
  have port : connection a = connection b := same.conn
  have clock : (buffers a).state + 208 = (buffers b).state + 208 :=
    congrArg (fun p : Buffers => p.state + 208) frameEq
  have stack := congrArg (fun p : Buffers => p.childSP os.profile) frameEq
  have inputs : TimerAgrees (req a) (clear m (req a)) (clear n (req b)) :=
    (same.fresh live).timer.transfer eq source.clear target.clear
  have cfg := config_pair h g e e' z.timer z'.timer v v' eq inputs
  have base := timer_entry_same (z:=z) (z':=z') e e' same
  refine timer_plan (timerOS os) (timerCall h e z.timer) (timerCall g e' z'.timer)
    (h.enter_timer e le.timer) (g.enter_timer e' re.timer) ?_ es fs r.plan r'.plan

  have text := (timer_base z.timer).trans (base.trans (timer_base z'.timer).symm)
  have sp := h.sp_eq.trans (stack.trans g.sp_eq.symm)

  have conn := h.conn.trans (port.trans g.conn.symm)
  have now := h.now.trans (clock.trans g.now.symm)
  exact ⟨cfg,text,sp,conn,now,timer_read_pair h g e e' v v' eq inputs conn now⟩

end Quic.DiscardSpace.Machine.X86_64
