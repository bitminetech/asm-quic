import Proofs.QuicOnLossTimerX86TimerSend
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


variable {k : ArmSite} {u : TimerPlacement a.calls k} {m : Bytes}
variable {c : Children Cpu} {pack : TimerEvents → c.Log}

structure SupportsTimer (a : Invocation os) (c : Children Cpu) (pack : TimerEvents → c.Log) : Prop where
  raw : ∀ s t, c.run .timer s t ↔ ∃ ret, timerLink s ret ∧ timerRaw (a.b.child .timer) ret s t
  witnessed : ∀ {k : ArmSite} {l : Load os.profile} {s t : Cpu} {m : Bytes} {es : TimerEvents}
    {u : TimerPlacement a.calls k} {h : TimerStart a k s} {e : Loaded l a},
    TimerEnv a u → View a.b (bytes s.mem) m → TimerResult h e u m es t → c.witness .timer s t (pack es)

structure Rearmed (a : Invocation os) (s : Cpu) (pc : Nat) (m : Bytes) : Prop extends Base a s pc where
  view : View a.b (bytes s.mem) (rearmed a.b m)
  status : s.regs.rax = 0

theorem callTimer (e : Loaded load a) (env : TimerEnv a u) (links : SupportsTimer a c pack)
    (h : TimerStart a k s) (saved : TimerSaved a s) (v : View a.b (bytes s.mem) m) :
    ∃ es t, TimerEventsFor a k m es ∧ Walk a c [.nested .timer (pack es)] s t ∧
      Rearmed a t (timerNext os k) m := by
  obtain ⟨es,t,r⟩ := h.checked_timer e u v (h.enter_timer e env)
  have pc : engine.pc s = some (a.b.child .timer) := congrArg some h.pc
  have unique : ∀ w, c.run .timer s w → t = w := by
    intro w other
    obtain ⟨ret,lr,raw⟩ := (links.raw _ _).mp other
    have hr : ret = a.b.resume os.profile k.index := Eq.trans (Eq.symm lr) h.link
    rw [hr] at raw
    exact SetLossTimer.RFC9002.First.unique r.run.1 raw
  have path : Walk a c [.nested .timer (pack es)] s t :=
    .call .timer pc ((links.raw _ _).mpr ⟨_,h.link,r.run.1⟩) (links.witnessed env v r) unique
  exact ⟨es,t,⟨load,s,t,h,e,u,env,v,r⟩,path,⟨r.back saved,r.view v,r.status⟩⟩

def timerJoinLog (p : Buffers) : List Event :=
  [⟨p.entry + 154, 5, []⟩]

theorem timerJoinScope (e : Loaded load a) :
    Scoped os.profile a.b (timerJoinLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 154) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem timerJoin (e : Loaded load a) (h : Rearmed a s 154 m) :
    ∃ t, Runs a (timerJoinLog a.b) s t ∧ Rearmed a t 512 m := by
  have p := h.here
  let t := ope961010000 s
  have pc : s.rip + 5 + (353) = a.b.entry + 512 := by
    rw [p.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have run := site42 e p (by rw [pc];exact canonicalSite e 512 (by decide))
  simp only [observe,p.pc] at run
  exact ⟨t,run,⟨⟨⟨pc,p.live,p.frame⟩,h.sp,h.bank,h.ambient⟩,h.view,h.status⟩⟩

def lossRearmLog (pack : TimerEvents → c.Log) (b : Buffers) (es : TimerEvents) :=
  ((lossSendTimerLog b).map Observation.step ++ [.nested .timer (pack es)]) ++ (timerJoinLog b).map Observation.step

theorem lossRearm (e : Loaded load a) {u : TimerPlacement a.calls .loss}
    (env : TimerEnv a u) (links : SupportsTimer a c pack) (entry : canonical (a.b.child .timer) = true)
    (h : Updated a s 139 m) :
    ∃ es t, TimerEventsFor a .loss m es ∧ Walk a c (lossRearmLog (c := c) pack a.b es) s t ∧
      Rearmed a t 512 m := by
  obtain ⟨v,run,start,saved,view⟩ := lossSendTimer e entry h
  obtain ⟨es,w,report,path,back⟩ := callTimer e env links start saved view
  have first := (tracked (c := c) run (lossSendTimerScope e)).append path
  have resume : timerNext os .loss = 154 := by cases os <;> rfl
  rw [resume] at back
  obtain ⟨t,go,fin⟩ := timerJoin e back
  exact ⟨es,t,report,first.append (tracked go (timerJoinScope e)),fin⟩

def probeRearmLog (pack : TimerEvents → c.Log) (b : Buffers) (es : TimerEvents) :=
  ((probeSendTimerLog b).map Observation.step ++ [.nested .timer (pack es)])

theorem probeRearm (e : Loaded load a) {u : TimerPlacement a.calls .probe}
    (env : TimerEnv a u) (links : SupportsTimer a c pack) (entry : canonical (a.b.child .timer) = true)
    (h : Updated a s 497 m) :
    ∃ es t, TimerEventsFor a .probe m es ∧ Walk a c (probeRearmLog (c := c) pack a.b es) s t ∧
      Rearmed a t 512 m := by
  obtain ⟨v,run,start,saved,view⟩ := probeSendTimer e entry h
  obtain ⟨es,w,report,path,back⟩ := callTimer e env links start saved view
  have first := (tracked (c := c) run (probeSendTimerScope e)).append path
  have resume : timerNext os .probe = 512 := by cases os <;> rfl
  rw [resume] at back
  exact ⟨es,w,report,first,back⟩

end Quic.OnLossTimer.X86_64
