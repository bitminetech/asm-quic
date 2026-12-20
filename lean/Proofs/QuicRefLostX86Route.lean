import Proofs.QuicRefLostRouting
import Proofs.QuicRefLostX86Probe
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
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

def Landed (a : Invocation os) (s : Cpu) : Route → Prop
  | .lookup mask => Testing a s 198 ∧ s.regs.r13 = mask
  | .crypto => Testing a s 47
  | .advertise mask => Testing a s 277 ∧ s.regs.rcx = mask
  | .retire => Testing a s 154
  | .ignore => Testing a s 282

private theorem join_probe (a : Invocation os) (s : Cpu) (q : Prop) [Decidable q] (hit miss : Nat)
    (flags : Cpu → Prop) (left right : Route) (first rest : List Event)
    (step : ∃ t, Steps (buffers a).entry first s t ∧
      Testing a t (if q then hit else miss) ∧ flags t)
    (yes : ∀ t, Testing a t hit → flags t → Landed a t left)
    (no : ∀ t, Testing a t miss → flags t →
      ∃ u, Steps (buffers a).entry rest t u ∧ Landed a u right) :
    ∃ t, Steps (buffers a).entry (first ++ if q then [] else rest) s t ∧
      Landed a t (if q then left else right) := by
  obtain ⟨u,path,arrived,mask⟩ := step
  by_cases test : q
  · rw [if_pos test] at arrived
    rw [if_pos test,List.append_nil,if_pos test]
    exact ⟨u,path,yes u arrived mask⟩
  rw [if_neg test] at arrived
  rw [if_neg test,if_neg test]
  obtain ⟨t,later,done⟩ := no u arrived mask
  exact ⟨t,path.append later,done⟩

def trail8 (p : Buffers) (v : UInt8) :=
  probe8Trace p ++ if v = 8 then [] else []

theorem route8_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 188) :
    ∃ t, Steps (buffers a).entry (trail8 (buffers a) (tag a)) s t ∧
      Landed a t (route8 (tag a)) :=
  join_probe a s (tag a = 8) 198 282 (fun t => t.regs.r13 = 1024)
    (.lookup 1024) .ignore (probe8Trace (buffers a)) []
    (probe8 e targets h)
    (fun _ atHit mask => ⟨atHit,mask⟩)
    (fun t atEnd _ => ⟨t,.stop t,atEnd⟩)

def trail7 (p : Buffers) (v : UInt8) :=
  probe7Trace p ++ if v = 7 then [] else trail8 p v

theorem route7_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 178) :
    ∃ t, Steps (buffers a).entry (trail7 (buffers a) (tag a)) s t ∧
      Landed a t (route7 (tag a)) :=
  join_probe a s (tag a = 7) 198 188 (fun t => t.regs.r13 = 512)
    (.lookup 512) (route8 (tag a)) (probe7Trace (buffers a)) (trail8 (buffers a) (tag a))
    (probe7 e targets h)
    (fun _ atHit mask => ⟨atHit,mask⟩)
    (fun _ atNext _ => route8_run e targets atNext)

def trail4 (p : Buffers) (v : UInt8) :=
  probe4Trace p ++ if v = 4 then [] else trail7 p v

theorem route4_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 168) :
    ∃ t, Steps (buffers a).entry (trail4 (buffers a) (tag a)) s t ∧
      Landed a t (route4 (tag a)) :=
  join_probe a s (tag a = 4) 198 178 (fun t => t.regs.r13 = 4096)
    (.lookup 4096) (route7 (tag a)) (probe4Trace (buffers a)) (trail7 (buffers a) (tag a))
    (probe4 e targets h)
    (fun _ atHit mask => ⟨atHit,mask⟩)
    (fun _ atNext _ => route7_run e targets atNext)

def trail9 (p : Buffers) (v : UInt8) :=
  probe9Trace p ++ if v = 9 then [] else trail4 p v

theorem route9_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 150) :
    ∃ t, Steps (buffers a).entry (trail9 (buffers a) (tag a)) s t ∧
      Landed a t (route9 (tag a)) :=
  join_probe a s (tag a = 9) 154 168 (fun _ => True)
    (.retire) (route4 (tag a)) (probe9Trace (buffers a)) (trail4 (buffers a) (tag a))
    (probe9 e targets h)
    (fun _ atHit _ => atHit)
    (fun _ atNext _ => route4_run e targets atNext)

def trail6 (p : Buffers) (v : UInt8) :=
  probe6Trace p ++ if v = 6 then [] else trail9 p v

theorem route6_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 142) (prev : s.regs.rcx = 256) :
    ∃ t, Steps (buffers a).entry (trail6 (buffers a) (tag a)) s t ∧
      Landed a t (route6 (tag a)) :=
  join_probe a s (tag a = 6) 277 150 (fun t => t.regs.rcx = 64)
    (.advertise 64) (route9 (tag a)) (probe6Trace (buffers a)) (trail9 (buffers a) (tag a))
    (probe6 e targets h prev)
    (fun _ atHit mask => ⟨atHit,mask⟩)
    (fun _ atNext _ => route9_run e targets atNext)

def trail5 (p : Buffers) (v : UInt8) :=
  probe5Trace p ++ if v = 5 then [] else trail6 p v

theorem route5_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 129) :
    ∃ t, Steps (buffers a).entry (trail5 (buffers a) (tag a)) s t ∧
      Landed a t (route5 (tag a)) :=
  join_probe a s (tag a = 5) 277 142 (fun t => t.regs.rcx = 256)
    (.advertise 256) (route6 (tag a)) (probe5Trace (buffers a)) (trail6 (buffers a) (tag a))
    (probe5 e targets h)
    (fun _ atHit mask => ⟨atHit,mask⟩)
    (fun _ atNext prev => route6_run e targets atNext prev)

def trail3 (p : Buffers) (v : UInt8) :=
  probe3Trace p ++ if v = 3 then [] else trail5 p v

theorem route3_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 116) :
    ∃ t, Steps (buffers a).entry (trail3 (buffers a) (tag a)) s t ∧
      Landed a t (route3 (tag a)) :=
  join_probe a s (tag a = 3) 277 129 (fun t => t.regs.rcx = 128)
    (.advertise 128) (route5 (tag a)) (probe3Trace (buffers a)) (trail5 (buffers a) (tag a))
    (probe3 e targets h)
    (fun _ atHit mask => ⟨atHit,mask⟩)
    (fun _ atNext _ => route5_run e targets atNext)

def trail1 (p : Buffers) (v : UInt8) :=
  probe1Trace p ++ if v = 1 then [] else trail3 p v

theorem route1_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 42) :
    ∃ t, Steps (buffers a).entry (trail1 (buffers a) (tag a)) s t ∧
      Landed a t (route1 (tag a)) :=
  join_probe a s (tag a = 1) 47 116 (fun _ => True)
    (.crypto) (route3 (tag a)) (probe1Trace (buffers a)) (trail3 (buffers a) (tag a))
    (probe1 e targets h)
    (fun _ atHit _ => atHit)
    (fun _ atNext _ => route3_run e targets atNext)

def trail2 (p : Buffers) (v : UInt8) :=
  probe2Trace p ++ if v = 2 then [] else trail1 p v

theorem route2_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 30) :
    ∃ t, Steps (buffers a).entry (trail2 (buffers a) (tag a)) s t ∧
      Landed a t (route2 (tag a)) :=
  join_probe a s (tag a = 2) 198 42 (fun t => t.regs.r13 = 0)
    (.lookup 0) (route1 (tag a)) (probe2Trace (buffers a)) (trail1 (buffers a) (tag a))
    (probe2 e targets h)
    (fun _ atHit mask => ⟨atHit,mask⟩)
    (fun _ atNext _ => route1_run e targets atNext)

end Quic.RefLost.X86_64
