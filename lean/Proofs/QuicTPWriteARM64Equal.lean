import Proofs.QuicTPWriteClaim
import Proofs.QuicTPWriteARM64Engine
import Expected.QuicTPWriteARM64Machine
import Proofs.QuicTPIntARM64Baseline
import Proofs.QuicTPWriteARM64Epilogue

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def History (a : Invocation os) (x : Input) (es : List (Observation CallLog)) : Prop :=
  ∃ middle, BodyTrace a x middle ∧ es =
    (saveLog os.profile a.b).map Observation.step ++ middle ++
      (restoreLog os.profile a.b).map Observation.step

structure Completed (a : Invocation os) (x : Input) (es : List (Observation CallLog)) (t : State) : Prop where
  path : Route engine os.profile a.b (children a) es a.initial t
  history : History a x es
  abi : restores a t
  status : reg t 0 = 0
  result : outcome a.b (bytes a.initial.mem) (bytes t.mem) x
  stable : Stable os.profile a.b (bytes t.mem) (bytes a.initial.mem)

variable {es fs : List (Observation CallLog)}

theorem execute (e : Loaded l a) (z : Environment a) (input : Inputs a.b (bytes a.initial.mem) x) :
    ∃ t es, Completed a x es t := by
  obtain ⟨s,first,saved,cursor⟩ := prologue e
  obtain ⟨u,cs,middle,hist,ready⟩ := cursor.body e input saved.stable saved.packet z
  obtain ⟨t,last,abi,status,done⟩ := epilogue e ready saved.toSaved
  have run := (Route.append (Route.block first (saveScope e)) middle).append
    (.block last (restoreScope e))
  exact ⟨t,_,run,⟨cs,hist,rfl⟩,abi,status,done.result,done.stable⟩

theorem Completed.returned (h : Completed a x es t) (e : Loaded l a) :
    First engine os.profile a.b (children a) a.initial t ∧
    ∀ u, First engine os.profile a.b (children a) a.initial u → t = u :=
  h.path.complete e.geometry.separate deterministic (congrArg some h.abi.1)

theorem History.limit (h : History a x es) (valid : Valid x) :
    cost charge es ≤ budget os.profile := by
  obtain ⟨middle,hist,rfl⟩ := h
  rw [costAppend,costAppend,costSteps,costSteps]
  have := hist.limit valid
  have : (saveLog os.profile a.b).length = 12 := rfl
  have : (restoreLog os.profile a.b).length = 6 := rfl
  rw [show budget os.profile = 5059 by cases os <;> rfl]
  omega

theorem History.same (e : Loaded l a) {b : Invocation os} {l' : Load os.profile}
    (f : Loaded l' b) (same : a.b = b.b) {y : Input} (job : x = y)
    (h : History a x es) (d : History b y fs) : es = fs := by
  subst y
  obtain ⟨left,lh,rfl⟩ := h
  obtain ⟨right,rh,rfl⟩ := d
  rw [lh.public e f same rh,same]

theorem finished {g : Guest os} (e : Admitted l g)
    (run : (registered os).returned g t) :
    ∃ es, Completed g.call g.job es t := by
  obtain ⟨u,es,h⟩ := execute e.1 g.env e.2
  have eq := (h.returned e.1).2 t run
  exact ⟨es,eq ▸ h⟩

theorem childProof (os : OS) : contracts os := by
  cases os with
  | linux => exact TPInt.ARM64.RegisteredTarget.linux_baseline_equal
  | macos => exact TPInt.ARM64.RegisteredTarget.macos_baseline_equal
  | windows => exact TPInt.ARM64.RegisteredTarget.windows_baseline_equal

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply Registered.implements _ (childProof os)
  · intro l g e
    have e : Admitted l g := e
    obtain ⟨t,es,c⟩ := execute e.1 g.env e.2
    exact ⟨t,c.returned e.1⟩
  · intro l g t e run
    have e : Admitted l g := e
    obtain ⟨es,c⟩ := finished e run
    exact ⟨e.1.geometry,e.2,es,c.path,c.history.limit e.2.valid⟩
  · intro l g t e run
    obtain ⟨es,c⟩ := finished e run
    exact ⟨congrArg some c.status,c.result,c.abi,c.stable⟩
  · intro l g t k h u e run f run' visible
    have e : Admitted l g := e
    have f : Admitted k h := f
    obtain ⟨es,c⟩ := finished e run
    obtain ⟨fs,d⟩ := finished f run'
    exact ⟨es,fs,c.path,d.path,History.same e.1 f.1 visible.1 visible.2 c.history d.history⟩

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.TPWrite.ARM64
