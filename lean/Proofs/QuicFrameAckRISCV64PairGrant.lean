import Proofs.QuicFrameAckRISCV64PairSave

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.Vget (relativeAddress)
open Quic.TPRead (Stores)
open PairCall (stack output)
open Quic.V2.RISCV64 (Guest Grants slot outAt savePhys)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {wire : Wire}
  {i n : Nat} {v : Address}

theorem pairImageByte (f : CallFrame a s) (v : Address) (hit : a.footprint (a.physical v).toNat) :
    (pairGuest a s).read s v = mappedRead a.physical a.initial v :=
  congrArg (fun x : Option (BitVec 8) => x.getD 0) (f.ram _ hit).symm

theorem pairLoaded (e : Loaded l a) (d : PairGrant l a) (h : PairReady a s wire) :
    let g := pairGuest a s
    V2.Linked.loaded g.l (g.read s) g.lease.executable (V2.Registered.frame .linuxRV g.key)
      ⟨g.out,24⟩ (V2.RISCV64.bytes.map UInt8.ofBitVec) (Vget.RISCV64.imageBytes.map UInt8.ofBitVec) := by
  obtain ⟨pos,mem⟩ := d.images.loaded e.geometry e.located e.link (read := mappedRead a.physical a.initial)
    (fun _ _ => rfl)
  refine ⟨pos,?_⟩
  intro block hit
  obtain ⟨valid,sep,dst,code⟩ := mem block hit
  rw [h.layout.frameEq]
  refine ⟨valid,sep,dst,?_⟩
  intro i hi
  obtain ⟨data,exec,fixed⟩ := code i hi
  exact ⟨(pairImageByte h.frame _ fixed).trans data,exec⟩

theorem pairGrants (e : Loaded l a) (d : PairGrant l a) (h : PairReady a s wire) :
    Grants (pairGuest a s) := by
  let g := pairGuest a s
  have land := pairPosition e s
  have geom := e.geometry
  have init := h.frame.platform
  have stable : ∀ {m}, V2.RISCV64.Frame g m → PlatformFrame a m := fun f => pairPlatform e h.frame f
  obtain ⟨misa,senv,menv,priv,_,_⟩ := e.live _ init
  obtain ⟨st,mode,eq,mp,_⟩ := e.translation s init.regs
  have status : g.status = st := by
    change (s.regs.get? .mstatus).getD _ = _
    rw [eq];rfl
  refine ⟨h.layout.owned geom a.executable,pairLoaded e d h,?_,?_,?_,
    word_seen h.sp (by decide),word_seen h.input (by decide),word_seen h.capacity (by decide),
    word_seen h.output (by decide),h.original e,fun i _ => pairAligned e s i,
    ?_,?_,?_,?_,PairCall.frameAlign geom,
    fun _ _ hit _ => pairInjective e hit,
    fun v ok => e.writeLinear v 8 (pairWord geom ok),d.contiguous,d.physical,?_,?_,?_,
    pairSaveChain e d h,misa,senv,menv,priv,eq.trans (congrArg some status.symm),?_,?_,
    fun m f => (e.live m (stable f)).2.2.2.2.1,
    fun m f => (e.live m (stable f)).2.2.2.2.2,?_,?_,?_,
    fun m f v hit => e.words m (stable f) v (pairWord geom hit),
    fun m f => d.ram s m init (stable f) h.bound,fun m f => d.words m (stable f),?_⟩
  · rw [pairBase e]
    exact ⟨(pairImageByte h.frame _ d.protectedPad.1).trans d.padding.1,
      (pairImageByte h.frame _ d.protectedPad.2).trans d.padding.2⟩
  · rw [pairBase e];exact h.pc
  · rw [pairResume e];exact h.returning
  · rw [land.2.2];decide +kernel
  · rw [land.2.1];decide +kernel
  · rw [land.2.1];decide +kernel
  · rw [land.2.2,land.1,land.2.1];decide +kernel
  · intro r mem i hi
    obtain ⟨valid,_,left,right,_⟩ := h.layout.inputs geom mem
    have hit := offset_in valid (a := r.base) (w := r.size) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
    exact pairOutside e s (left _ hit) (right _ hit)
  · rw [pairLeaf e];exact d.images.single.valid
  · rw [pairLeaf e]
    have hit := inside_offset (PairCall.stackValid geom) (d := 128) (w := 16)
      (by change 128+16 ≤ 160;decide) (by decide)
    exact fun v x y => d.images.single.stackSep geom v x (submem hit y)
  · rw [show (pairGuest a s).status = st from status];exact mp
  · intro m f
    obtain ⟨_,next,_,_,ok⟩ := e.translation m (stable f).regs
    exact ⟨next,ok⟩
  · intro m f site mem
    rw [pairBase e]
    exact d.fetch m (stable f) site mem
  · intro m f p n ok
    obtain ⟨addr,rd,transform,_⟩ := e.reads m (stable f) p n (h.pairRead geom ok)
    rcases (h.pairRead geom ok).1 with rfl|rfl|rfl|rfl <;>
      exact ⟨⟨a.physical p,addr,rd⟩,transform⟩
  · intro m f j hj
    exact e.byteStores m (stable f) _ (pairByte (s := s) geom (.inl ⟨112+j,by omega,rfl⟩)).1
  · intro m f off ho
    rw [pairLeaf e]
    exact d.leaf m (stable f) off ho

end Quic.FrameAck.RISCV64
