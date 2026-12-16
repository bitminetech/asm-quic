import Proofs.QuicRefLostX86Find
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


theorem Spills.push {m : Mem} (h : Spills p s m) (w : Address) :
    Spills p s (pushed p m w) :=
  ⟨(pushed_keep p m w (i := 64) (by decide)).trans h.savedrbx,
    (pushed_keep p m w (i := 56) (by decide)).trans h.savedrbp,
    (pushed_keep p m w (i := 48) (by decide)).trans h.savedr12,
    (pushed_keep p m w (i := 40) (by decide)).trans h.savedr13,
    (pushed_keep p m w (i := 72) (by decide)).trans h.link⟩

structure Launched (a : Invocation os) (k : Site) (s : Cpu) : Prop where
  pc : s.rip = childEntry (buffers a) k
  running : s.ms = none
  sp : s.regs.rsp = frame (buffers a) - 8
  link : s.mem.readSize .q s.regs.rsp = linkPC (buffers a) k
  fixed : Fixed a s
  saved : Spills (buffers a) a.initial s.mem
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

theorem launch_site (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (k : Site) (pc : AtSite a s (callOffset k)) :
    let t := launch (buffers a) k s
    Steps (buffers a).entry [callEvent (buffers a) k] s t ∧ Launched a k t ∧
      View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have w := pushed_frame e.geometry s.mem (linkPC p k)
  refine ⟨launch_run e targets h k pc,⟨rfl,h.running,rfl,pushed_link e.geometry _ _,
    h.fixed,h.saved.push _,h.writes.trans (w.weaken fun _ => Or.inr)⟩,?_⟩
  exact keep_state w e.geometry.stateValid fun _ st sp => e.geometry.stateApart _ st (stack_in sp)


structure FindStart (a : Invocation os) (s : Cpu) : Prop extends Launched a .find s where
  state : s.regs.rdi = (buffers a).state
  arg : s.regs.rsi = (buffers a).request
  base : s.regs.rbx = (buffers a).state
  refPtr : s.regs.rbp = frameRef a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem
  out : s.regs.rdx = (buffers a).arg os.profile

theorem find_start (e : Loaded l a) (targets : Targets (buffers a)) (h : FindReady a s) :
    let t := launch (buffers a) .find s
    Steps (buffers a).entry [callEvent (buffers a) .find] s t ∧ FindStart a t := by
  obtain ⟨run,entered,_⟩ := launch_site e targets h.toControl _ h.pc
  exact ⟨run,entered,h.state, h.arg, h.base, h.refPtr, h.stack.trans (pushed_frame e.geometry _ _), h.out⟩

def prefixTrace (p : Buffers) (ref : Address) (k : UInt8) :=
  openTrace p ref k ++ [findSetup p] ++ [callEvent p .find]

theorem prefix_run (e : Loaded l a) (targets : Targets (buffers a))
    {mask : Address} (tracked : route (tag a) = .lookup mask) :
    ∃ t, Steps (buffers a).entry (prefixTrace (buffers a) (frameRef a) (tag a)) a.initial t ∧
      FindStart a t ∧ t.regs.r13 = mask := by
  obtain ⟨s,run,arrived⟩ := dispatch tracked e targets
  change Testing a s 198 ∧ s.regs.r13 = mask at arrived
  obtain ⟨h,bits⟩ := arrived
  obtain ⟨u,step,ready,held⟩ := find_ready e targets h.toGate bits h.pc
  obtain ⟨call,start⟩ := find_start e targets ready
  exact ⟨_,(run.append step).append call,start,held⟩

end Quic.RefLost.X86_64
