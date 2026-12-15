import Expected.QuicStreamResetLocalARM64Access
import Expected.QuicStreamResetLocalModel

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

inductive FullSteps (wrapper drop receiver callee : Address) : List Event → State → State → Prop where
  | stop (s : State) : FullSteps wrapper drop receiver callee [] s s
  | drop {s u t : State} {i : Fin StreamDrop.ARM64.words.length} {events : List Event}
      (pc : s.pc = drop + BitVec.ofNat 64 (4 * i.val))
      (step : Step (StreamDrop.ARM64.program drop) s u)
      (tail : FullSteps wrapper drop receiver callee events u t) :
      FullSteps wrapper drop receiver callee (StreamDrop.ARM64.observe drop i.val s :: events) s t
  | callee {s u t : State} {i : Fin Quic.HeapFree.ARM64.words.length} {events : List Event}
      (pc : s.pc = callee + BitVec.ofNat 64 (4 * i.val))
      (step : Step (Quic.HeapFree.ARM64.program callee) s u)
      (tail : FullSteps wrapper drop receiver callee events u t) :
      FullSteps wrapper drop receiver callee (Quic.HeapFree.ARM64.observe callee i.val s :: events) s t
  | receiver {s u t : State} {i : Fin StreamDropRx.ARM64.words.length} {events : List Event}
      (pc : s.pc = receiver + BitVec.ofNat 64 (4 * i.val))
      (step : Step (StreamDropRx.ARM64.program receiver) s u)
      (tail : FullSteps wrapper drop receiver callee events u t) :
      FullSteps wrapper drop receiver callee (StreamDropRx.ARM64.observe receiver i.val s :: events) s t
  | wrapper {s u t : State} {i : Fin words.length} {events : List Event}
      (pc : s.pc = wrapper + BitVec.ofNat 64 (4 * i.val))
      (step : Step (program wrapper) s u)
      (tail : FullSteps wrapper drop receiver callee events u t) :
      FullSteps wrapper drop receiver callee (observe wrapper i.val s :: events) s t

def run {os : OS} (l : Load os.profile) (a : Invocation os) (events : List Event) (r : State) : Prop :=
  FullSteps (buffers a).entry (buffers a).dropEntry ((buffers a).receiver os.profile).entry (buffers a).heapEntry events a.initial r ∧ r.pc = continuation l

/-- Each wrapper-only segment consists of retired reset instructions.
    A cleanup segment starts at the actual call destination and includes
    the callee's checked receiver and allocator calls. -/
def allCalls {os : OS} (l : Load os.profile) (a : Invocation os) (es : List Event) (r : State) : Prop :=
  a.caller = l ∧
  (Steps (buffers a).entry es a.initial r ∨
   ∃ pre inner post, ∃ c : StreamDrop.ARM64.Invocation os, ∃ t,
    es = pre ++ inner ++ post ∧
    Steps (buffers a).entry pre a.initial c.initial ∧
    StreamDrop.ARM64.buffers c = (buffers a).drop os.profile ∧ c.callee = a.heapLoad ∧
    StreamDrop.ARM64.Ready a.callee c ∧
    StreamDrop.ARM64.run a.callee c inner t ∧ StreamDrop.ARM64.allCalls a.callee c inner t ∧
    Steps (buffers a).entry post t r)

noncomputable def registered (os : OS) : Model os.profile where
  Initial := Invocation os
  Final := State
  entry := Ready
  run := run
  buffers := buffers
  before := fun a => bytes a.initial.mem
  after := fun s => bytes s.mem
  input := fun a => a.input
  status := fun s => reg s 0
  abi := fun l a r => r.pc = continuation l ∧ r.sp = a.initial.sp ∧
    r.status = .Running ∧ r.vregs = a.initial.vregs ∧
    (∀ j : BitVec 5, 18 ≤ j.toNat → r.regs.read j = a.initial.regs.read j) ∧
    ∀ v, r.mem.perm v = a.initial.mem.perm v
  callsValid := allCalls

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def MacosExpected : Prop := Equal (requirements (registered .macos))
def WindowsExpected : Prop := Equal (requirements (registered .windows))

end Quic.StreamResetLocal.ARM64
