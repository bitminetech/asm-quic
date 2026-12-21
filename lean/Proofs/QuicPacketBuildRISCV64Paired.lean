import Proofs.QuicPacketBuildRISCV64Complete


noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.AppFrames.Registered (Views)
variable {d : FrameMap .linuxRV} {other : Invocation} {r : Load .linuxRV} {es fs : FramesLog}

open Quic.AppFrames.Registered (byteView)
open Quic.StreamFree.Registered (wordAt)

theorem FramesObserved.lengthEq (e : Loaded l a) (e' : Loaded r other)
    (z : FramesImage a d) (z' : FramesImage other d)
    (buf : a.b = other.b) (pub : a.publicHeader = other.publicHeader)
    (headers : Headers a.b (bytes a a.initial) (bytes other other.initial) a.publicHeader)
    (left : FramesObserved a d es) (right : FramesObserved other d fs) :
    payloadSize a.b (bytes a a.initial) = payloadSize other.b (bytes other other.initial) := by
  obtain ⟨v,xs,gap,s,t,h,img,done⟩ := left
  obtain ⟨w,ys,skip,u,y,j,img',done'⟩ := right
  have start := h.entry e z
  have start' := j.entry e' z'
  have first := h.head.frameResult (r := a.b.entry+466) (targets := d.targets)
    e.geometry h.selected start.geometry (fun _ fit => mappedWord fit rfl) e.ownership
  have second := j.head.frameResult (r := other.b.entry+466) (targets := d.targets)
    e'.geometry j.selected start'.geometry (fun _ fit => mappedWord fit rfl) e'.ownership
  let b := frameBuf .linuxRV a.b (payloadStart a.b) (a.b.entry+466) d.targets
  have loan : FramesOut.Registered.Loans b (wordAt (bytes a s)) a.publicHeader a.payloadLoan :=
    start.ownership.original start.geometry (fun _ fit => mappedWord fit rfl)
  have shared : FramesOut.Registered.Headers b (bytes a s) (bytes other u) a.publicHeader := by
    intro i live fit
    have one := h.head.headers (header := a.publicHeader) e.geometry
    have two := j.head.headers (header := other.publicHeader) e'.geometry
    rw [← buf,← pub] at two
    exact (one i live fit).trans ((headers i live fit).trans (two i live fit).symm)
  have packet : ∀ i < 160, FramesOut.Registered.packetAt b (byteView (bytes a s)) i =
      FramesOut.Registered.packetAt b (byteView (bytes other u)) i := by
    intro i hi
    have one := h.head.publicPacket e.geometry h.selected i hi
    have two := j.head.publicPacket e'.geometry j.selected i hi
    rw [← buf] at two
    exact one.trans two.symm
  have result := FramesOut.Registered.pairedOutcome loan shared packet ⟨.linuxRV,a.b.entry,d.app.targets⟩
  unfold payloadSize
  rw [← first.wire,← second.wire,← buf]
  exact result.app.length

theorem pairedRuns (e : Loaded l a) (e' : Loaded r other)
    {img : Images a d} {img' : Images other d} (calls : a.calls = other.calls)
    (buf : a.b = other.b) (pub : a.publicHeader = other.publicHeader)
    (metadata : streamSchedule a = streamSchedule other)
    (headers : Headers a.b (bytes a a.initial) (bytes other other.initial) a.publicHeader)
    {xs ys : List (Observation FullLog)} {t u : RAMMachine}
    (left : Complete img xs t) (right : Complete img' ys u) : xs = ys := by
  obtain ⟨one,h,rfl⟩ := left.seen
  obtain ⟨two,j,rfl⟩ := right.seen
  have front : frontRoute FramesLog a = frontRoute FramesLog other := by
    unfold frontRoute headerRoute initialRoute encodeLog clearRoute zeroEvents clearKey spaceRoute
    rw [buf,calls]
    rfl
  have tail : one = two := by
    unfold Suffix at h j
    by_cases cut : a.b.space = 0 ∧ retryBudget a.b < retryCount a.b
    · rw [if_pos cut] at h
      rw [if_pos (by rw [← buf];exact cut)] at j
      exact h.trans j.symm
    rw [if_neg cut] at h
    rw [if_neg (by rw [← buf];exact cut)] at j
    obtain ⟨es,seen,rfl⟩ := h
    obtain ⟨fs,seen',rfl⟩ := j
    have same := FramesObserved.equal e e' img.frames img'.frames buf pub metadata headers seen seen'
    have len := FramesObserved.lengthEq e e' img.frames img'.frames buf pub headers seen seen'
    rw [same,len,buf]
  rw [combinedLog,combinedLog,front,buf,tail]

end Quic.PacketBuild.RISCV64
