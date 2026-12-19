import Proofs.QuicTPWriteRISCV64Fragment
import Proofs.QuicTPIntRISCV64Admission
import Proofs.QuicTPIntRISCV64Stage

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
variable {i : Fin 3} {x : Address} {n : Nat} {p : StagePlan}

structure Segment (a : Invocation) (s : RAMMachine) (i : Fin 3) (n : Nat)
    (x : Address) (p : StagePlan) : Prop where
  valid : x.toNat < 2^62
  start : n ≤ 16
  data : p.data = operands a x (RISCV64.cursor a.b n)
  material : p.material = fragment a n (stageWire x valid)
  physical : p.leaf.physical = a.physical (temp a.b 160)
  padding : p.leaf.upper = 1
  grant : ∃ h, StageGrant s (a.b.child .integer) i p.data h p.material p.leaf
  framed : PlatformFrame a (stageDone (a.b.child .integer) i p)

theorem StageStart.certify (h : StageStart a i s x (RISCV64.cursor a.b n))
    (e : Loaded l a) (z : Environment a) (hn : n ≤ 16) (valid : x.toNat < 2^62) :
    ∃ p, Segment a s i n x p := by
  let d := operands a x (RISCV64.cursor a.b n)
  let bs := stageWire x valid
  let m := fragment a n bs
  let b := a.b.child .integer
  let w := bridging a s i x (RISCV64.cursor a.b n)
  obtain ⟨st,mode,g⟩ := h.writerPlace e z
  let c := writerContext a i (writerStart a s i x (RISCV64.cursor a.b n)) st mode
  have setup := h.writerEntry e z
  have placed := admitWriter _ _ _ d c g setup valid
  have f : PlatformFrame a w := h.frame.bridge _ _ _
  have pre := f.writingFrame e i x (RISCV64.cursor a.b n) 7
  have fetch := pre.nestedFetch e z (writerCallIndex i)
  obtain ⟨pos,small⟩ := wireValid valid
  have area : CopyArea a m := fragment_area e hn small pos
  have returned (t : RAMMachine) (trace) (ran : Vput.RISCV64.final c = .ok (some trace) t) :=
    h.writerReturn e z valid g ran
  have start (t : RAMMachine) (trace) (ran : Vput.RISCV64.final c = .ok (some trace) t)
      (payload : ∀ j (hj : j < m.wire.length),
        t.mem[(Vput.wireAddress c.physical j).toNat]? = some m.wire[j]) :
      CopyStart a (writerResultStage i) m (stageCopyStart t b i d m) :=
    (returned t trace ran).copy z small payload x n
  have grant : StageGrant s b i d valid m c :=
    ⟨h.bridge e z,f.writerSetup e z _ _ _,fetch,g,rfl,rfl,rfl,area.represented,
      area.injective e,e.cursorFree z,
      fun t trace ran => (returned t trace ran).ram e z _,
      fun t trace ran payload => (start t trace ran payload).entry e z area⟩
  refine ⟨⟨d,m,c⟩,valid,hn,rfl,rfl,rfl,rfl,⟨valid,grant⟩,?_⟩
  obtain ⟨image,bytes⟩ := fetch.fetch
  obtain ⟨t,trace,_,_,ran,_,_,_,_,_,_,_,_,_,payload,_⟩ :=
    writer_call_equal w b i d image setup fetch.atSiteEven fetch.targetEven fetch.zca
      fetch.landing fetch.stagedZca bytes c placed
  have wire : ∀ j (hj : j < m.wire.length),
      t.mem[(Vput.wireAddress c.physical j).toNat]? = some m.wire[j] := by
    change ∀ j (hj : j < bs.length), t.mem[(Vput.wireAddress c.physical j).toNat]? = some bs[j]
    unfold bs stageWire
    intro j hj
    rw [List.getElem_map]
    exact payload j (by simpa only [List.length_map] using hj)
  have eq : TPInt.RISCV64.writerReturn c = t := by rw [TPInt.RISCV64.writerReturn,ran]
  change PlatformFrame a (copyDone (stageCopyStart (TPInt.RISCV64.writerReturn c) b i d m) b (writerResultStage i) m)
  rw [eq]
  exact (start t trace ran wire).finish e z area

theorem Segment.entry (h : Segment a s i n x p) :
    ∃ b, StageEntry s (a.b.child .integer) i p.data b p.material p.leaf :=
  let ⟨b,g⟩ := h.grant
  ⟨b,admitStage g⟩

theorem Segment.size (h : Segment a s i n x p) : p.material.wire.length ≤ 8 := by
  rw [h.material]
  exact (wireValid h.valid).2

theorem Segment.inputs (h : Segment a s i n x p) :
    Vput.RISCV64.value p.leaf = x ∧ Vput.RISCV64.available p.leaf = 8 := by
  obtain ⟨_,g⟩ := h.entry
  exact ⟨g.leaf.value.trans (congrArg WriterSetupData.value h.data),g.leaf.capacity⟩

end Quic.TPWrite.RISCV64
