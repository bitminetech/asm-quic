import Proofs.QuicFrameAckPairSetup
import Proofs.QuicFrameAckX86SingleCall
import Expected.QuicV2X86_64Baseline

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.Vget (relativeAddress Apart AlignedExtent)
open Quic.TPRead (Stores)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.FrameAck.Registered.PairCall (stack output key site loan)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {wire : Wire}

def pairOS : OS → Vget.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem pairProfile (os : OS) : os.profile = (pairOS os).profile := by cases os <;> rfl

structure PairReady (a : Invocation os) (s : Cpu) (wire : Wire) : Prop where
  frame : Framed a s
  direction : s.flags.df = false
  live : s.ms = none
  pc : s.rip = a.b.child .pair
  returning : s.mem.readSize .q s.regs.rsp = resume a.b .extra
  sp : s.regs.rsp = childSP os.profile a.b
  input : s.regs.rdi = a.b.slot os.profile
  capacity : s.regs.rsi = arg os.profile a.b 16
  dest : s.regs.rdx = arg os.profile a.b 24
  size : s.mem.readSize .q s.regs.rsi = clipped .extra wire
  data : Stores s.mem.read (a.b.slot os.profile) (window .extra wire)

structure PairGrant (l : Load os.profile) (a : Invocation os) : Prop where
  images : PairCall.Images l a.b a.executable a.initial.mem.read V2.X86_64.image Vget.X86_64.bytes
  canon : V2.X86_64.Canon (a.b.child .pair) 219

theorem pairReturn (a : Invocation os) :
    resume a.b .extra = a.b.entry + BitVec.ofNat 64 (Call.extra.next os.profile) := by
  cases os <;> rfl

theorem pairAway (e : Loaded l a) :
    V2.X86_64.Away (a.b.child .pair) (resume a.b .extra) := by
  obtain ⟨x,y,z⟩ := PairCall.distances e.incoming.1 e.located e.link
  have leaf : a.b.child .pair - 57968 = a.b.child .single := by
    have diff : a.b.child .pair - a.b.child .single = 57968 := z.trans (by cases os <;> rfl)
    bv_omega
  rw [V2.X86_64.Away,leaf,pairReturn a,x,y]
  cases os <;> decide +kernel

theorem pairGrants (e : Loaded l a) (d : PairGrant l a) (z : SingleGrant a) (wire : Wire) :
    V2.X86_64.Grants (key os.profile a.b wire) := by
  have g := e.geometry
  have fs : V2.Registered.frameSize os.profile = 144 := by cases os <;> rfl
  have size : (stack os.profile a.b).size = 152 := by cases os <;> rfl
  have fp : V2.X86_64.fp (key os.profile a.b wire) = (stack os.profile a.b).base := by
    cases os <;> rfl
  have al := PairCall.frameAlign g
  have a8 : os.profile.stack = 8 := by cases os <;> rfl
  have sv := PairCall.stackValid g
  have sc := PairCall.stackHit g
  obtain ⟨wv,cv,wi,ci,ws,cs,osf⟩ := PairCall.argumentRegions g wire
  have canon : ∀ v n, inside (a.b.scratch os.profile) v n → V2.X86_64.Canon v n :=
    fun _ _ hit _ hi => (e.writable _ (.inr (.inr (.inr (offset_in g.scratch hit hi))))).2
  have body := d.images.pair
  have dec := d.images.single
  have bs := regionApart (n := (stack os.profile a.b).size) sv body.valid (fun v h q => body.stackSep g v q h)
  have ds := regionApart (n := (stack os.profile a.b).size) sv dec.valid (fun v h q => dec.stackSep g v q h)
  have bo := regionApart (PairCall.outputValid g) body.valid (fun v h q => body.outSep g v q h)
  have ret : canonical (resume a.b .extra) = true :=
    (e.executable _ (g.site (d := callOffset .extra + 5) (by rw [Quic.FrameAck.X86_64.size os];decide))).2
  rw [size] at sc ws cs osf bs ds
  rw [pairReturn a] at ret
  have away := pairAway e
  rw [pairReturn a] at away
  refine ⟨d.canon,z.canonicalCode,dec.valid,by rw [fp];exact canon _ _ sc,
    by rw [fp,al,a8],?_,?_,?_,?_,wv,cv,canon _ _ wi,canon _ _ ci,canon _ _ (PairCall.outputHit g),
    ret,away,by rw [fp];exact ws,by rw [fp];exact cs,by rw [fp];exact bs,by rw [fp];exact ds,
    bo,by rw [fp];exact osf⟩
  · rw [fp]
    simpa [relativeAddress] using PairCall.frameExtent (i := 0) (n := 8) g (by rw [fs];decide) (by decide) (by decide)
  · rw [fp]
    exact PairCall.frameExtent (i := 56) (n := 16) g (by rw [fs];decide) (by decide) (by decide)
  · rw [fp]
    exact PairCall.frameExtent (i := 40) (n := 8) g (by rw [fs];decide) (by decide) (by decide)
  · rw [fp]
    exact PairCall.frameExtent (i := 48) (n := 8) g (by rw [fs];decide) (by decide) (by decide)

end Quic.FrameAck.X86_64
