import Expected.QuicOnLossTimerPeriodReport
import Expected.QuicOnLossTimerUnackedReport
import Expected.QuicOnLossTimerRISCV64Guest
import Expected.QuicOnLossTimerRISCV64PeriodRaw
import Expected.QuicOnLossTimerRISCV64UnackedRaw
import Expected.QuicOnLossTimerRISCV64TimerRun
import Expected.QuicOnLossTimerRISCV64TidyRun

noncomputable section
namespace Quic.OnLossTimer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered


open Quic.SetLossTimer (Space)
open Quic.CryptoUnacked (Access publicKey)
open Quic.Put24.Contract (Profile)

inductive CallLog where
  | space (events : List Quic.Space.Registered.TraceEvent)
  | detect (events : DetectLog)
  | tidy (events : TidyLog)
  | timer (events : List TimerEvent)
  | period (events : List PTOPeriodUncapped.Event)
  | unacked (events : List CryptoUnacked.Access)

def charge : CallLog → Nat
  | .space es => es.length
  | .detect es => DetectLoss.Machine.RISCV64.count es
  | .tidy es => es.length
  | .timer es => es.length
  | .period es => es.length
  | .unacked es => es.length

def returnSite (b : Buffers) (p : Profile) (i : Fin 10) :=
  let delta := ((callSite p i).edge.site - (linkMap p).entry).toNat
  b.entry + BitVec.ofNat 64 (delta + p.callLength)

def spaceAccess (b : Buffers) (p : Profile) (i : Fin 10) : Quic.Space.Registered.Public :=
  ⟨b.child .space,b.work p + 16,b.work p + 24,b.fp p,returnSite b p i⟩

def periodArguments (b : Buffers) (m : Bytes) (x : Address) : PTOPeriodUncapped.PublicWords :=
  let v := (recoveryInputs b m).recovery
  ⟨x,v.smooth,v.variance,v.delay,v.backoff⟩

def periodInvocation (a : Invocation) (s : RAMMachine) : PTOPeriodUncapped.RISCV64.Call :=
  ⟨s,a.b.child .period,a.b.connection,a.b.work .linuxRV,a.b.work .linuxRV + 8,
    a.b.fp .linuxRV,returnSite a.b .linuxRV 5⟩

def PeriodChecked (a : Invocation) (x : Address) (s : RAMMachine)
    (es : List PTOPeriodUncapped.Event) (t : RAMMachine) : Prop :=

  ∃ (ctx : PTOPeriodUncapped.RISCV64.FullContext)
      (out : PTOPeriodUncapped.RISCV64.OutputRAM ctx)
      (u : PTOPeriodUncapped.RISCV64.BaselineState),
    ctx.p = periodInvocation a s ∧ ctx.map = mapping a s ∧
    out.physical = a.physical (a.b.work .linuxRV + 8) ∧ t = u.machine ∧
    PeriodReport PTOPeriodUncapped.RISCV64.model
      (periodKey .linuxRV a.b (periodArguments a.b (mappedBytesView a.physical a.initial) x)) ⟨ctx,out,s⟩ es u

def rewindInvocation (a : Invocation) (z : UnackedEnv a) (q : Space) (r : SentRing) (s : RAMMachine) :
    CryptoUnacked.RISCV64.Guest :=
  ⟨s,r.layout a.b .linuxRV q,sentWord a.b (mappedBytesView a.physical a.initial) q,r.slots,[],a.b.childSP .linuxRV,mapping a s,a.physical,z.footprint⟩

def rewindKey (a : Invocation) (q : Space) (r : SentRing) :=
  publicKey (a.calls 8) (a.b.childSP .linuxRV) (r.layout a.b .linuxRV q) r.slots

def RewindChecked (a : Invocation) (z : UnackedEnv a) (q : Space) (r : SentRing)
    (s : RAMMachine) (es : List Access) (t : RAMMachine) : Prop :=
  ∃ w : CryptoUnacked.RISCV64.Guest, w.machine = t ∧
    UnackedReport (CryptoUnacked.RISCV64.registered) (a.calls 8) (rewindKey a q r)
      (rewindInvocation a z q r s) es w

def TimerChecked (a : Invocation) (s : RAMMachine) (es : List TimerEvent) (t : RAMMachine) :=
  ∃ (k : ArmSite) (v : SetLossTimer.RFC9002.RISCV64.Invocation .linux),
    v.cpu = s ∧ SetLossTimer.RFC9002.RISCV64.Admitted v ∧
    TimerRun (a.b.child .timer) (returnSite a.b .linuxRV k.index) s es t ∧
    (SetLossTimer.RFC9002.RISCV64.registered .linux).permitted v es ∧
    (SetLossTimer.RFC9002.RISCV64.registered .linux).scheduled v es ∧ es.length ≤ 390

def actual (a : Invocation) (z : Environment a) : Callee → RAMMachine → RAMMachine → Prop
  | .space => spaceRaw
  | .detect => detectRaw z.detect
  | .tidy => tidyRaw a
  | .timer => fun s t => ∃ ret, timerLink s ret ∧ timerRaw (a.b.child .timer) ret s t
  | .period => periodRaw (a.b.child .period) (returnSite a.b .linuxRV 5)
  | .unacked => unackedRaw (a.b.child .unacked) (returnSite a.b .linuxRV 8)

def recorded (a : Invocation) (z : Environment a) (k : Callee) (s t : RAMMachine) (log : CallLog) : Prop :=
  match k, log with
  | .space, .space es => ∃ i : Fin 10, SpaceRun a (a.calls i) s es t ∧ es.length ≤ 7 ∧
      Quic.Space.Registered.Footprint .linuxRV (spaceAccess a.b .linuxRV i)
  | .detect, .detect es => DetectRun z.detect s es t
  | .tidy, .tidy es => RingTidy.RISCV64.FullEntry (tidyCall a s) ∧
      tidyReturn a (returnSite a.b .linuxRV 2) es s t
  | .timer, .timer es => TimerChecked a s es t
  | .period, .period es => ∃ x, PeriodChecked a x s es t
  | .unacked, .unacked es => ∃ q r, RewindChecked a z.unacked q r s es t
  | _, _ => False

abbrev children (a : Invocation) (z : Environment a) : Children RAMMachine :=
  ⟨CallLog,actual a z,recorded a z⟩

end Quic.OnLossTimer.RISCV64
