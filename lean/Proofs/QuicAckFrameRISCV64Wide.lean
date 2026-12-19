import Proofs.QuicOnOpenStreamResults
import Proofs.QuicAckFrameRISCV64Loop

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


open Quic.StreamDropRx (read_write_eq)
open Quic.HeapAlloc.Registered (offset_nat)
variable {off : Nat} {b : Buffers}

theorem copiedWord (g : Geometry .linuxRV b) {m : Bytes}
    (wire : ContainsWire .linuxRV b m v) (fit : off + (Varint.encodeList v).length ≤ 1184)
    (full : (Varint.encodeList v).length = 8) (word : Address)
    (eq : word.toNat = readLE m (b.wire .linuxRV).toNat 8) :
    Copying .linuxRV b m (written m (dest b off) word) off v (Varint.encodeList v).length := by
  have bound : off + 8 ≤ 1184 := by omega
  have pos := g.destNat (off := off) (by omega)
  have same : readLE (written m (dest b off) word) (dest b off).toNat 8 =
      readLE m (b.wire .linuxRV).toNat 8 := by
    have h := read_write_eq m ⟨(dest b off).toNat,8,word.toNat⟩
    change readLE (written m (dest b off) word) (dest b off).toNat 8 = word.toNat % 2^64 at h
    exact h.trans ((Nat.mod_eq_of_lt word.isLt).trans eq)
  refine ⟨wire,fit,Nat.le_refl _,?_,?_,?_⟩
  · intro x hx
    have outside : ¬ ((dest b off).toNat ≤ x.toNat ∧ x.toNat < (dest b off).toNat + 8) := by
      intro inWord
      apply hx.2.1
      change b.state.toNat ≤ x.toNat ∧ x.toNat < b.state.toNat + 1184
      omega
    simp only [written,Write.apply,if_neg outside]
  · intro x hit
    have outside : ¬ ((dest b off).toNat ≤ x.toNat ∧ x.toNat < (dest b off).toNat + 8) := by
      intro inWord
      apply g.stateApart (by simp) x _ hit
      change b.state.toNat ≤ x.toNat ∧ x.toNat < b.state.toNat + 1184
      omega
    simp only [written,Write.apply,if_neg outside]
  · rw [List.take_length]
    apply packet.ofChange fit
    · intro j hj
      rw [← pos]
      exact (Quic.OnOpenStream.sameBytes same j (by omega)).trans (wire j hj)
    · intro j hj apart
      unfold written Write.apply
      dsimp only
      rw [if_neg (by omega)]

def wideLog (b : Buffers) (k : Fin 6) (off : Nat) : List Event :=
  [⟨address b.entry (putBegin k + 42),fetchWidth (address b.entry (putBegin k + 42)) (putBegin k + 42),[(.read,b.wire .linuxRV,8)]⟩,
   ⟨address b.entry (putBegin k + 44),fetchWidth (address b.entry (putBegin k + 44)) (putBegin k + 44),[(.write,dest b off,8)]⟩]

theorem wordStore (e : Loaded l a) (s : RAMMachine) (pos : Nat)
    {ptr : Address} (ok : canWrite a.b ptr 8) (fit : ptr.toNat + 8 ≤ 2^64) (x : Address) :
    bytes a (storeStep l.actualEntry pos s (a.physical ptr) 8 (x.setWidth (8*8))) =
      written (bytes a s) ptr x := by
  have eq : bytes a (storeStep l.actualEntry pos s (a.physical ptr) 8 (x.setWidth (8*8))) =
      bytes a (patch s (a.physical ptr) 8 (x.setWidth (8*8))) := bytes_mem_congr (by rfl)
  rw [eq,store_bytes e fit ok]
  simp [written]

theorem wide (e : Loaded l a) (p : At (a := a) l s (putBegin k + 42))
    (q : Three s (dest a.b off) (a.b.wire .linuxRV) 8)
    (align : (dest a.b off).toNat % 8 = 0) (wire : ContainsWire .linuxRV a.b (bytes a s) v)
    (fit : off + (Varint.encodeList v).length ≤ 1184) (full : (Varint.encodeList v).length = 8) :
    ∃ t, Runs a (wideLog a.b k off) s t ∧ At (a := a) l t (putBegin k + 46) ∧
      Three t (dest a.b off) (a.b.wire .linuxRV) 8 ∧ Steady s t ∧
      (HasWord s 14 8 → HasWord t 14 8) ∧ Copying .linuxRV a.b (bytes a s) (bytes a t) off v (Varint.encodeList v).length := by
  have g := e.geometry
  have ptr : inside a.b.arena (dest a.b off) 8 := by
    change a.b.state.toNat ≤ (dest a.b off).toNat ∧ (dest a.b off).toNat + 8 ≤ a.b.state.toNat + 1184
    rw [g.destNat (by omega)]
    omega
  have allow : canWrite a.b (dest a.b off) 8 := ⟨by decide,align,.inr (.inl ptr)⟩
  have read : canRead a.b (a.b.wire .linuxRV) 8 :=
    ⟨by decide,g.wireCell.aligned,.inr (.inr (.inr g.wireCell.read))⟩
  let val := mappedBytes (mapping a s) (a.b.wire .linuxRV) 8
  obtain ⟨rr,pu⟩ := one_load8 e p (moveSite42 k).1 (src := 11) (dst := 15)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ q.src 0 (moveEnc42 k) _ (BitVec.add_zero _)
    read (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [(moveSite42 k).2] at pu
  let u := regStep l.actualEntry (putBegin k + 42) s 15 val
  change At (a := a) l u (putBegin k + 44) at pu
  have data : HasWord u 15 val := word_set (validReg _ (by decide)) _
  have qu : Three u (dest a.b off) (a.b.wire .linuxRV) 8 := q.move (by decide)
  have st : Steady s u := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  obtain ⟨rw0,pt⟩ := one_store8 e pu (moveSite44 k).1 (base := 10) (src := 15)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ qu.dst data 0 (moveEnc44 k)
    (BitVec.add_zero _) allow align
  rw [(moveSite44 k).2] at pt
  have run := rr.append rw0
  rw [atMove42,atMove44,q.see11,reg10 qu.dst] at run
  refine ⟨_,?_,pt,qu.store,st.store,fun z => (z.regKeep (by decide)).storeKeep,?_⟩
  · rw [wideLog,e.located.entry]
    exact run
  · have stored := wordStore e u (putBegin k + 44) allow (subvalid g.state ptr) val
    have mem : bytes a u = bytes a s := moveMem a s _ _ _ _
    rw [mem] at stored
    rw [stored]
    exact copiedWord g wire fit full val (mapped_readLE _ _ _ _ g.wireCell.fit)

end Quic.AckFrame.RISCV64
