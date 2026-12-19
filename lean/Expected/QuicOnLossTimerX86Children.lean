import Expected.QuicOnLossTimerPeriodReport
import Expected.QuicOnLossTimerUnackedReport
import Expected.QuicOnLossTimerX86Guest
import Expected.QuicOnLossTimerX86PeriodRaw
import Expected.QuicOnLossTimerX86UnackedRaw
import Expected.QuicOnLossTimerX86TimerRun
import Expected.QuicOnLossTimerX86TidyRun

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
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
  | .detect es => DetectLoss.Machine.X86_64.count es
  | .tidy es => es.length
  | .timer es => es.length
  | .period es => es.length
  | .unacked es => es.length

def returnSite (b : Buffers) (p : Profile) (i : Fin 10) :=
  let delta := ((callSite p i).edge.site - (linkMap p).entry).toNat
  b.entry + BitVec.ofNat 64 (delta + p.callLength)

def spaceAccess (b : Buffers) (p : Profile) (i : Fin 10) : Quic.Space.Registered.Public :=
  ⟨b.child .space,b.work p + 16,b.work p + 24,b.childSP p,returnSite b p i⟩

def periodArguments (b : Buffers) (m : Bytes) (x : Quic.Baseline.Address) : PTOPeriodUncapped.PublicWords :=
  let v := (recoveryInputs b m).recovery
  ⟨x,v.smooth,v.variance,v.delay,v.backoff⟩

def timerPlatform : OS → SetLossTimer.RFC9002.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def rewindLoad {os : OS} (a : Invocation os) : Load (unackedOS os).profile :=
  cast (congrArg Load (show os.profile = (unackedOS os).profile from by cases os <;> rfl)) (a.calls 8)

variable {os : OS}

def PeriodChecked (a : Invocation os) (x : Address) (s : Cpu)
    (es : List PTOPeriodUncapped.Event) (t : Cpu) : Prop :=
  PeriodReport (PTOPeriodUncapped.X86_64.model (periodOS os))
    (periodKey os.profile a.b (periodArguments a.b (bytes a.initial.mem) x)) s es t

def rewindInvocation (a : Invocation os) (q : Space) (r : SentRing) (s : Cpu) :
    CryptoUnacked.X86_64.Guest :=
  ⟨s,r.layout a.b os.profile q,sentWord a.b (bytes a.initial.mem) q,r.slots,[]⟩

def rewindKey (a : Invocation os) (q : Space) (r : SentRing) :=
  publicKey (rewindLoad a) (a.b.childSP os.profile) (r.layout a.b os.profile q) r.slots

def RewindChecked (a : Invocation os) (q : Space) (r : SentRing)
    (s : Cpu) (es : List Access) (t : Cpu) : Prop :=
  ∃ w : CryptoUnacked.X86_64.Guest, w.machine = t ∧
    UnackedReport (CryptoUnacked.X86_64.registered (unackedOS os)) (rewindLoad a) (rewindKey a q r)
      (rewindInvocation a q r s) es w

def TimerChecked (a : Invocation os) (s : Cpu) (es : List TimerEvent) (t : Cpu) :=
  ∃ (k : ArmSite) (v : SetLossTimer.RFC9002.X86_64.Invocation (timerPlatform os)),
    v.cpu = s ∧ SetLossTimer.RFC9002.X86_64.Admitted v ∧
    TimerRun (a.b.child .timer) (returnSite a.b os.profile k.index) s es t ∧
    (SetLossTimer.RFC9002.X86_64.registered (timerPlatform os)).permitted v es ∧
    (SetLossTimer.RFC9002.X86_64.registered (timerPlatform os)).scheduled v es ∧ es.length ≤ 370

def actual (a : Invocation os) (z : Environment a) : Callee → Cpu → Cpu → Prop
  | .space => spaceRaw (a.b.child .space)
  | .detect => detectRaw z.detect
  | .tidy => tidyRaw (a.b.child .tidy) (returnSite a.b os.profile 2)
  | .timer => fun s t => ∃ ret, timerLink s ret ∧ timerRaw (a.b.child .timer) ret s t
  | .period => periodRaw (a.b.child .period) (returnSite a.b os.profile 5)
  | .unacked => unackedRaw (a.b.child .unacked) (returnSite a.b os.profile 8)

def recorded (a : Invocation os) (z : Environment a) (k : Callee) (s t : Cpu) (log : CallLog) : Prop :=
  match k, log with
  | .space, .space es => ∃ i : Fin 10, SpaceRun (a.calls i) s es t ∧ es.length ≤ 7 ∧
      Quic.Space.Registered.Footprint os.profile (spaceAccess a.b os.profile i)
  | .detect, .detect es => DetectRun z.detect s es t
  | .tidy, .tidy es => RingTidy.X86_64.ExecutionEntry (a.b.child .tidy) s ∧
      tidyReturn (a.b.child .tidy) (returnSite a.b os.profile 2) es s t
  | .timer, .timer es => TimerChecked a s es t
  | .period, .period es => ∃ x, PeriodChecked a x s es t
  | .unacked, .unacked es => ∃ q r, RewindChecked a q r s es t
  | _, _ => False

abbrev children (a : Invocation os) (z : Environment a) : Children Cpu :=
  ⟨CallLog,actual a z,recorded a z⟩

end Quic.OnLossTimer.X86_64
