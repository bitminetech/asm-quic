import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64PCCert
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

open Quic.RISCV64.WordRAM

structure PCBinding (a : Invocation) (l : Load .linuxRV) (s : RAMMachine)
    (c : PersistentCongestion.RISCV64.Entry) : Prop where
  initial : c.initial = s
  base : c.base = l.actualEntry
  conn : c.conn = connection a
  span : c.span = pcSpan a
  map : c.map = mapping a s
  phys : c.physical = fun off => a.physical (connection a + off)
  ret : c.target = continuation l

theorem PCStart.core (h : PCStart a s) (e : Loaded l a) (lookup : RecordEnv a d) (z : PCEnv a d) :
    ∃ c, PCBinding a (d.load .persistent) s c := by
  let p := buffers a
  have g := e.geometry
  have pc := (destination (bound_calls e d) .persistent).symm
  have ret := (continuation_eq (bound_calls e d) .persistent).symm
  have span := g.stackArgArea e.stackAligned _ (.inr rfl)
  obtain ⟨status,mode,st,priv,tr⟩ := e.translation s h.fixed
  refine ⟨⟨s,childEntry p .persistent,connection a,pcSpan a,frame p,linkPC p .persistent,
    mapping a s,z.footprint,pcScope a (d.load .persistent),z.ordinary s h.fixed,z.words s h.fixed,
    fun off => a.physical (connection a+off),h.pc,h.conn,h.arg,h.sp,h.link,g.frame_align e.stackAligned,
    ?_,?_,?_,?_,(e.live s h.fixed).1,⟨status,st,priv⟩,⟨mode,tr⟩,a.input.fullExtent g,
    span.2,?_,?_,a.input.apartSlot g span.1,?_,fun _ m => pc_fetch_scope e z m,?_,
    fun _ ok => .inl ⟨rfl,rfl,ok⟩,?_,?_,?_,?_,pc_distinct e⟩,rfl,pc,rfl,rfl,rfl,rfl,ret⟩
  · unfold linkPC
    rw [buffer_entry e]
    exact address_aligned e _ (by decide)
  · exact (h.fixed.1 .misa (by unfold volatileReg;decide)).symm.trans lookup.misa
  · exact (h.fixed.1 .senvcfg (by unfold volatileReg;decide)).symm.trans lookup.supervisor
  · exact (h.fixed.1 .menvcfg (by unfold volatileReg;decide)).symm.trans lookup.machine
  · rw [pc]
    exact z.installed.valid
  · rw [pc]
    exact a.input.apartCode g z.installed
  · intro i member
    have even := (pc_fetch_room member).1
    have aligned : (childEntry p .persistent).toNat % 4 = 0 := pc_aligned e
    apply halfword_aligned_of_toNat
    unfold CCLost.relativeAddress
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [pc];exact z.fetch s h.fixed
  · intro v ok
    obtain ⟨translate,data,_⟩ := e.loads s h.fixed _ _ (pc_reads e v ok)
    exact ⟨a.physical _,translate,data⟩
  · exact fun v ok => (e.loads s h.fixed _ _ (pc_reads e v ok)).2.2.1
  · intro off ok
    have w := e.stores s h.fixed _ _ (pc_write_scope e off ok)
    exact ⟨w.trans,w.permit,w.data,w.unmasked,⟨status,st,priv⟩,(e.live s h.fixed).1,mode,tr⟩
  · intro off ok i hi
    rw [← e.writeLinear _ _ (pc_write_scope e off ok) i hi]
    exact z.reserve off ok i hi

private theorem recovery_fields {u v w x y z g h i u' v' w' x' y' z' g' h' i' : Address}
    (a1 : u = u') (a2 : v = v') (a3 : w = w') (a4 : x = x') (a5 : y = y')
    (a6 : z = z') (a7 : g = g') (a8 : h = h') (a9 : i = i') :
    PersistentCongestion.RecoveryState.mk u v w x y z g h i =
      PersistentCongestion.RecoveryState.mk u' v' w' x' y' z' g' h' i' := by
  rw [a1,a2,a3,a4,a5,a6,a7,a8,a9]

theorem PCStart.values (h : PCStart a s) (e : Loaded l a) {child : Load .linuxRV} {c : PersistentCongestion.RISCV64.Entry} (b : PCBinding a child s c) :
    PersistentCongestion.RISCV64.before c = recovery (arena a s) a.input.c ∧
    PersistentCongestion.RISCV64.spanValue c = spanWord a.input.x := by
  have view : View (buffers a) (arena a s) (arena a s) := fun _ _ => rfl
  constructor
  · unfold PersistentCongestion.RISCV64.before
    simp only [b.map,b.conn]
    exact recovery_fields
      (prior_word (s := s) view e (a.input.connField 2288 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2272 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2280 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2096 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2256 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2264 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2248 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2232 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2240 (by decide) (by decide)))
  · rw [PersistentCongestion.RISCV64.spanValue,b.span,b.map]
    exact (mappedWord (a := a) (s := s) (stackFit e.geometry (d := 176) (by decide)).2.2 rfl).trans h.span

theorem PCStart.summary (h : PCStart a s) (e : Loaded l a) {child : Load .linuxRV} {c : PersistentCongestion.RISCV64.Entry} (b : PCBinding a child s c)
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) :
    PersistentCongestion.Linked.ExactSummary (PersistentCongestion.RISCV64.before c)
      (batch a.input.x.history (scanResult a.input.x).lost) (PersistentCongestion.RISCV64.spanValue c) := by
  obtain ⟨state,value⟩ := h.values e b
  rw [state,value]
  exact a.input.exactSpan valid ne (h.reduced.sample valid)

end Quic.DetectLoss.Machine.RISCV64
