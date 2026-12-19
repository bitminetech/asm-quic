import Proofs.QuicOnLossTimerRISCV64TimerSend
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


variable {k : ArmSite} {u : TimerPlacement a.calls k} {m : Bytes}
variable {c : Children RAMMachine} {pack : TimerEvents → c.Log}

structure SupportsTimer (a : Invocation) (c : Children RAMMachine) (pack : TimerEvents → c.Log) : Prop where
  raw : ∀ s t, c.run .timer s t ↔ ∃ ret, timerLink s ret ∧ timerRaw (a.b.child .timer) ret s t
  witnessed : ∀ {k : ArmSite} {l : Load .linuxRV} {s t : RAMMachine} {m : Bytes} {es : TimerEvents}
    {u : TimerPlacement a.calls k} {h : TimerStart a k s} {e : Loaded l a},
    TimerEnv a u → View a.b (bytes a s) m → TimerResult h e u m es t → c.witness .timer s t (pack es)

structure Rearmed (a : Invocation) (s : RAMMachine) (pc : Nat) (m : Bytes) : Prop extends Base a s pc where
  view : View a.b (bytes a s) (rearmed a.b m)
  status : HasWord s 10 0

theorem callTimer (e : Loaded load a) (env : TimerEnv a u) (links : SupportsTimer a c pack)
    (h : TimerStart a k s) (saved : TimerSaved a s) (v : View a.b (bytes a s) m) :
    ∃ es t, TimerEventsFor a k m es ∧ Walk a c [.nested .timer (pack es)] s t ∧
      Rearmed a t (timerNext k) m := by
  obtain ⟨es,t,r⟩ := h.checked_timer e u v (h.enter_timer e env)
  have pc : engine.pc s = some (a.b.child .timer) := h.pc
  have unique : ∀ w, c.run .timer s w → t = w := by
    intro w other
    obtain ⟨ret,lr,raw⟩ := (links.raw _ _).mp other
    have hr : ret = a.b.resume .linuxRV k.index := Option.some.inj (Eq.trans (Eq.symm lr) h.link)
    rw [hr] at raw
    exact SetLossTimer.RFC9002.First.unique r.run.1 raw
  have path : Walk a c [.nested .timer (pack es)] s t :=
    .call .timer pc ((links.raw _ _).mpr ⟨_,h.link,r.run.1⟩) (links.witnessed env v r) unique
  exact ⟨es,t,⟨load,s,t,h,e,u,env,v,r⟩,path,⟨r.back saved,r.view v,r.status⟩⟩

def timerJoinLog (p : Buffers) : List Event :=
  [⟨p.entry + 120, 4, []⟩]

theorem timerJoinScope (e : Loaded load a) :
    Scoped .linuxRV a.b (timerJoinLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem timerJoin (e : Loaded load a) (h : Rearmed a s 120 m) :
    ∃ t, Runs a (timerJoinLog a.b) s t ∧ Rearmed a t 364 m := by
  have p := h.here
  rw [e.caller] at p
  have eq : address load.actualEntry 120 + sign_extend (m := 64) (244 : BitVec 21) =
      address load.actualEntry 364 := by unfold address;rw [BitVec.add_assoc];rfl
  obtain ⟨run,pc⟩ := one_jal e p (by decide) (244) rfl eq (by decide)
  refine ⟨_,?_,⟨⟨?_,h.sp.jump,h.bank,h.framed.mem pc.frame rfl⟩,h.view,h.status.jump⟩⟩
  · unfold timerJoinLog
    rw [e.entry]
    simpa only [observe,e.width] using run
  · rw [e.caller];exact pc

def lossRearmLog (pack : TimerEvents → c.Log) (b : Buffers) (es : TimerEvents) :=
  ((lossSendTimerLog b).map Observation.step ++ [.nested .timer (pack es)]) ++ (timerJoinLog b).map Observation.step

theorem lossRearm (e : Loaded load a) {u : TimerPlacement a.calls .loss}
    (env : TimerEnv a u) (links : SupportsTimer a c pack)
    (h : Updated a s 110 m) :
    ∃ es t, TimerEventsFor a .loss m es ∧ Walk a c (lossRearmLog (c := c) pack a.b es) s t ∧
      Rearmed a t 364 m := by
  obtain ⟨v,run,start,saved,view⟩ := lossSendTimer e h
  obtain ⟨es,w,report,path,back⟩ := callTimer e env links start saved view
  have first := (tracked (c := c) run (lossSendTimerScope e)).append path
  have resume : timerNext .loss = 120 := by rfl
  rw [resume] at back
  obtain ⟨t,go,fin⟩ := timerJoin e back
  exact ⟨es,t,report,first.append (tracked go (timerJoinScope e)),fin⟩

def probeRearmLog (pack : TimerEvents → c.Log) (b : Buffers) (es : TimerEvents) :=
  ((probeSendTimerLog b).map Observation.step ++ [.nested .timer (pack es)])

theorem probeRearm (e : Loaded load a) {u : TimerPlacement a.calls .probe}
    (env : TimerEnv a u) (links : SupportsTimer a c pack)
    (h : Updated a s 354 m) :
    ∃ es t, TimerEventsFor a .probe m es ∧ Walk a c (probeRearmLog (c := c) pack a.b es) s t ∧
      Rearmed a t 364 m := by
  obtain ⟨v,run,start,saved,view⟩ := probeSendTimer e h
  obtain ⟨es,w,report,path,back⟩ := callTimer e env links start saved view
  have first := (tracked (c := c) run (probeSendTimerScope e)).append path
  have resume : timerNext .probe = 364 := by rfl
  rw [resume] at back
  exact ⟨es,w,report,first,back⟩

end Quic.OnLossTimer.RISCV64
