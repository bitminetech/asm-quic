import Proofs.QuicTPWriteClaim
import Proofs.QuicTPWriteRISCV64Engine
import Expected.QuicTPWriteRISCV64Machine
import Proofs.QuicTPIntRISCV64Baseline
import Proofs.QuicTPWriteRISCV64Epilogue

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def History (a : Invocation) (x : Input) (es : List (Observation CallLog)) : Prop :=
  ∃ middle, BodyTrace a x middle ∧ es =
    (saveLog a.b).map Observation.step ++ middle ++
      (restoreLog a.b).map Observation.step

structure Completed (a : Invocation) (x : Input) (es : List (Observation CallLog)) (t : RAMMachine) : Prop where
  path : Route engine .linuxRV a.b (children a) es a.initial t
  history : History a x es
  abi : restores a t
  status : t.regs.get? .x10 = some 0
  result : outcome a.b (bytes a a.initial) (bytes a t) x
  stable : Stable .linuxRV a.b (bytes a t) (bytes a a.initial)

variable {es fs : List (Observation CallLog)}

theorem execute (e : Loaded l a) (z : Environment a) (input : Inputs a.b (bytes a a.initial) x) :
    ∃ t es, Completed a x es t := by
  obtain ⟨s,first,saved,cursor⟩ := prologue e
  obtain ⟨u,cs,middle,hist,ready⟩ := cursor.body e input saved.stable saved.packet z
  obtain ⟨t,last,abi,status,done⟩ := epilogue e ready saved.toSaved
  have run := (Route.append (Route.block first.path (saveScope e)) middle).append
    (.block last.path (restoreScope e))
  exact ⟨t,_,run,⟨cs,hist,rfl⟩,abi,status,done.result,done.stable⟩

theorem Completed.returned (h : Completed a x es t) (e : Loaded l a) :
    First engine .linuxRV a.b (children a) a.initial t ∧
    ∀ u, First engine .linuxRV a.b (children a) a.initial u → t = u :=
  h.path.complete e.geometry.separate deterministic h.abi.1

theorem History.limit (h : History a x es) (valid : Valid x) :
    cost charge es ≤ budget .linuxRV := by
  obtain ⟨middle,hist,rfl⟩ := h
  rw [costAppend,costAppend,costSteps,costSteps]
  have := hist.limit valid
  have : (saveLog a.b).length = 17 := rfl
  have : (restoreLog a.b).length = 12 := rfl
  rw [show budget .linuxRV = 4474 by rfl]
  omega

theorem History.same (e : Loaded l a) {b : Invocation} {l' : Load .linuxRV}
    (f : Loaded l' b) (same : a.b = b.b) {y : Input} (job : x = y)
    (h : History a x es) (d : History b y fs) : es = fs := by
  subst y
  obtain ⟨left,lh,rfl⟩ := h
  obtain ⟨right,rh,rfl⟩ := d
  rw [lh.public e f same rh,same]

theorem finished {g : Guest} (e : Admitted l g)
    (run : registered.returned g t) :
    ∃ es, Completed g.call g.job es t := by
  obtain ⟨u,es,h⟩ := execute e.1 g.env e.2
  have eq := (h.returned e.1).2 t run
  exact ⟨es,eq ▸ h⟩

theorem linux_equal : LinuxExpected := by
  apply Registered.implements registered TPInt.RISCV64.RegisteredTarget.linux_baseline_equal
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
    exact ⟨c.status,c.result,c.abi,c.stable⟩
  · intro l g t k h u e run f run' visible
    have e : Admitted l g := e
    have f : Admitted k h := f
    obtain ⟨es,c⟩ := finished e run
    obtain ⟨fs,d⟩ := finished f run'
    exact ⟨es,fs,c.path,d.path,History.same e.1 f.1 visible.1 visible.2 c.history d.history⟩

end Quic.TPWrite.RISCV64
