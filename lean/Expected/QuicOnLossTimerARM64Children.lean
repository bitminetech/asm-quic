import Expected.QuicOnLossTimerPeriodReport
import Expected.QuicOnLossTimerUnackedReport
import Expected.QuicOnLossTimerARM64Guest
import Expected.QuicOnLossTimerARM64PeriodRaw
import Expected.QuicOnLossTimerARM64UnackedRaw
import Expected.QuicOnLossTimerARM64TimerRun
import Expected.QuicOnLossTimerARM64TidyRun

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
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
  | .detect es => DetectLoss.Machine.ARM64.count es
  | .tidy es => es.length
  | .timer es => es.length
  | .period es => es.length
  | .unacked es => es.length

def returnSite (b : Buffers) (p : Profile) (i : Fin 10) :=
  let delta := ((callSite p i).edge.site - (linkMap p).entry).toNat
  b.entry + BitVec.ofNat 64 (delta + p.callLength)

def spaceAccess (b : Buffers) (p : Profile) (i : Fin 10) : Quic.Space.Registered.Public :=
  ⟨b.child .space,b.work p + 16,b.work p + 24,b.fp p,returnSite b p i⟩

def periodArguments (b : Buffers) (m : Bytes) (x : Quic.Baseline.Address) : PTOPeriodUncapped.PublicWords :=
  let v := (recoveryInputs b m).recovery
  ⟨x,v.smooth,v.variance,v.delay,v.backoff⟩

def timerPlatform : OS → SetLossTimer.RFC9002.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def rewindLoad {os : OS} (a : Invocation os) : Load (unackedOS os).profile :=
  cast (congrArg Load (show os.profile = (unackedOS os).profile from by cases os <;> rfl)) (a.calls 8)

variable {os : OS}

def PeriodChecked (a : Invocation os) (x : Address) (s : State)
    (es : List PTOPeriodUncapped.Event) (t : State) : Prop :=
  PeriodReport (PTOPeriodUncapped.ARM64.model (periodOS os))
    (periodKey os.profile a.b (periodArguments a.b (bytes a.initial.mem) x)) s es t

def rewindInvocation (a : Invocation os) (q : Space) (r : SentRing) (s : State) :
    CryptoUnacked.ARM64.Guest :=
  ⟨s,r.layout a.b os.profile q,sentWord a.b (bytes a.initial.mem) q,r.slots,[]⟩

def rewindKey (a : Invocation os) (q : Space) (r : SentRing) :=
  publicKey (rewindLoad a) (a.b.childSP os.profile) (r.layout a.b os.profile q) r.slots

def RewindChecked (a : Invocation os) (q : Space) (r : SentRing)
    (s : State) (es : List Access) (t : State) : Prop :=
  ∃ w : CryptoUnacked.ARM64.Guest, w.machine = t ∧
    UnackedReport (CryptoUnacked.ARM64.registered (unackedOS os)) (rewindLoad a) (rewindKey a q r)
      (rewindInvocation a q r s) es w

def TimerChecked (a : Invocation os) (s : State) (es : List TimerEvent) (t : State) :=
  ∃ (k : ArmSite) (v : SetLossTimer.RFC9002.ARM64.Invocation (timerPlatform os)),
    v.cpu = s ∧ SetLossTimer.RFC9002.ARM64.Admitted v ∧
    TimerRun (a.b.child .timer) (returnSite a.b os.profile k.index) s es t ∧
    (SetLossTimer.RFC9002.ARM64.registered (timerPlatform os)).permitted v es ∧
    (SetLossTimer.RFC9002.ARM64.registered (timerPlatform os)).scheduled v es ∧ es.length ≤ 365

def actual (a : Invocation os) (z : Environment a) : Callee → State → State → Prop
  | .space => spaceRaw (a.b.child .space)
  | .detect => detectRaw z.detect
  | .tidy => tidyRaw (a.b.child .tidy) (returnSite a.b os.profile 2)
  | .timer => fun s t => ∃ ret, timerLink s ret ∧ timerRaw (a.b.child .timer) ret s t
  | .period => periodRaw (a.b.child .period) (returnSite a.b os.profile 5)
  | .unacked => unackedRaw (a.b.child .unacked) (returnSite a.b os.profile 8)

def recorded (a : Invocation os) (z : Environment a) (k : Callee) (s t : State) (log : CallLog) : Prop :=
  match k, log with
  | .space, .space es => ∃ i : Fin 10, SpaceRun (a.calls i) s es t ∧ es.length ≤ 7 ∧
      Quic.Space.Registered.Footprint os.profile (spaceAccess a.b os.profile i)
  | .detect, .detect es => DetectRun z.detect s es t
  | .tidy, .tidy es => RingTidy.ARM64.ExecutionEntry (a.b.child .tidy) s ∧
      tidyReturn (a.b.child .tidy) (returnSite a.b os.profile 2) es s t
  | .timer, .timer es => TimerChecked a s es t
  | .period, .period es => ∃ x, PeriodChecked a x s es t
  | .unacked, .unacked es => ∃ q r, RewindChecked a q r s es t
  | _, _ => False

abbrev children (a : Invocation os) (z : Environment a) : Children State :=
  ⟨CallLog,actual a z,recorded a z⟩

end Quic.OnLossTimer.ARM64
