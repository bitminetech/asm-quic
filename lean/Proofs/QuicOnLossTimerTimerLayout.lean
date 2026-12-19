import Expected.QuicOnLossTimerTimerImage
import Proofs.QuicOnLossTimerTimerFields

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002
open Quic.SetLossTimer.RFC9002.Registered (Binding Loaded codeRegions)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {l : Load pr} {d : Calls pr} {k : ArmSite} {p : Buffers}
variable {u : TimerPlacement d k} {mem : Bytes} {orig read : Address → BitVec 8}
variable {ex live : Address → Prop}

theorem Geometry.timer_layout (g : Geometry pr p)
    (img : TimerImage p u orig ex) :
    SetLossTimer.RFC9002.Registered.Geometry u.load (p.childSP pr) p.connection p.clock := by
  have fit := timer_stack g
  have conn := g.connection
  have now := g.clock
  have stack (v) (hit : (timerStack pr p).Contains v) :=
    StreamFree.Registered.submem (Geometry.scratchStack pr p) (timer_below g hit).1
  have data {v : Address} (h : (Region.mk p.connection PTOPeriod.connectionSize).Contains v) :
      p.arena.Contains v :=
    ⟨Nat.le_trans conn.1 h.1,Nat.lt_of_lt_of_le h.2 conn.2⟩
  refine ⟨⟨g.child_aligned.trans (timer_slot_size pr).symm,
    g.connExtent.1,g.clockAlign⟩,fit.1,Nat.le_trans fit.2.1.2 g.scratch,
    ?_,?_,timer_outside u⟩
  · intro r member v hv hr
    apply g.stateApart (by simp) v _ (stack v hv)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact data hr
    · exact ⟨Nat.le_trans now.1 hr.1,Nat.lt_of_lt_of_le hr.2 now.2⟩
  · intro r member
    obtain ⟨valid,ram,st⟩ := img.areas r member
    exact ⟨valid,fun v hv code => st v code (stack v hv),fun v hv code => ram v code (data hv)⟩

theorem TimerImage.bind (img : TimerImage p u orig ex) (g : Geometry pr p)
    (h : Bound l d p) (im : readsImage orig p.entry (fetchImage pr))
    (kept : ∀ v, ¬ Writable pr p v → read v = orig v)
    (enabled : ∀ v, ex v → live v) :
    Binding u.load read live := by
  have preserve (pc : Address) (bs : List UInt8)
      (ram : (Region.mk pc bs.length).Disjoint p.arena)
      (st : (Region.mk pc bs.length).Disjoint (p.stack pr))
      (before : Loaded orig ex pc bs) : Loaded read live pc bs := by
    refine ⟨before.1,?_⟩
    intro i hi
    have here := offset_in before.1
      (show inside (Region.mk pc bs.length) pc bs.length from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
    obtain ⟨byte,x⟩ := before.2 i hi
    exact ⟨(kept _ (fun w => w.elim (ram _ here) (fun v => st _ here (StreamFree.Registered.submem (Geometry.scratchStack pr p) v)))).trans byte,
      enabled _ x⟩
  constructor
  · have area := img.areas _ (by unfold codeRegions; exact List.mem_cons_self)
    exact preserve _ _ area.2.1 area.2.2 img.text
  · obtain ⟨valid,ram,st,bytes⟩ := u.caller h g im
    exact preserve _ _ (fun v hr hs => ram v hs hr) (fun v hr hs => st v hs hr)
      ⟨valid,fun i hi => ⟨bytes i hi,img.callerExec i hi⟩⟩
  · intro e he
    obtain ⟨ram,st,bytes⟩ := img.branches e he
    exact preserve _ _ ram st bytes

end Quic.OnLossTimer.Registered
