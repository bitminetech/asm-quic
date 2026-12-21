import Proofs.QuicStreamReadGeometry
import Proofs.QuicOnOpenStreamResults
import Proofs.QuicPacketBuildRISCV64FieldMove

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : VarField}


open Quic.StreamDropRx (read_write_eq)
open Quic.HeapAlloc.Registered (offset_nat)
variable {off : Nat} {b : Buffers}

open Quic.StreamFrame.Registered (Placed)
open Quic.StreamRead (address_toNat)

def srcBase (b : Buffers) := localPtr .linuxRV b 24

theorem srcOK (g : Geometry .linuxRV b) :
    canRead b (srcBase b) 8 ∧ (srcBase b).toNat + 8 ≤ 2^64 := by
  have h : inside (b.stack .linuxRV) (srcBase b) 8 :=
    g.localInside (off := 24) (by decide) (by decide)
  exact ⟨⟨by decide,g.localAlign (off := 24) (by decide) (by decide),.inr (.inr (.inr h))⟩,subvalid g.stack h⟩

theorem srcAddr (b : Buffers) (j : Nat) :
    Quic.StreamRead.address (srcBase b) j = Vput.wireAddress (VarField.out .linuxRV b) j := by
  simp only [Quic.StreamRead.address,srcBase,localPtr,VarField.out,bodyStart,Vput.wireAddress,
    BitVec.ofNat_add,BitVec.add_assoc]
  rw [← BitVec.add_assoc 16#64 8#64];rfl

theorem copiedWord (g : Geometry .linuxRV b) {m : Bytes}
    (wire : Encoded .linuxRV b k m) (fit : b.start + off + (k.encoded b).length ≤ 1184)
    (full : (k.encoded b).length = 8) (word : Address)
    (eq : word.toNat = readLE m (srcBase b).toNat 8) :
    Placed m (written m (b.atByte off) word) (b.atByte off) (k.encoded b) := by
  have lim := g.atByteBound fit
  have avail := (srcOK g).2
  have same : readLE (written m (b.atByte off) word) (b.atByte off).toNat 8 =
      readLE m (srcBase b).toNat 8 := by
    have h := read_write_eq m ⟨(b.atByte off).toNat,8,word.toNat⟩
    change readLE (written m (b.atByte off) word) (b.atByte off).toNat 8 = word.toNat % 2^64 at h
    exact h.trans ((Nat.mod_eq_of_lt word.isLt).trans eq)
  constructor
  · intro j hj
    rw [address_toNat _ _ (by omega)]
    refine (Quic.OnOpenStream.sameBytes same j (by omega)).trans ?_
    rw [← address_toNat (srcBase b) j (by omega),srcAddr]
    exact wire.wire j hj
  · intro x out
    unfold written Write.apply
    dsimp only
    rw [if_neg (by omega)]

def wideLog (b : Buffers) (k : VarField) (off : Nat) : List Event :=
  [⟨address b.entry (putBegin k + 42),fetchWidth (address b.entry (putBegin k + 42)) (putBegin k + 42),[(.read,srcBase b,8)]⟩,
   ⟨address b.entry (putBegin k + 44),fetchWidth (address b.entry (putBegin k + 44)) (putBegin k + 44),[(.write,b.atByte off,8)]⟩]

theorem wordStore (e : Loaded l a) (s : RAMMachine) (pos : Nat)
    {ptr : Address} (ok : canWrite a.b ptr 8) (fit : ptr.toNat + 8 ≤ 2^64) (x : Address) :
    bytes a (storeStep l.actualEntry pos s (a.physical ptr) 8 (x.setWidth (8*8))) =
      written (bytes a s) ptr x := by
  have eq : bytes a (storeStep l.actualEntry pos s (a.physical ptr) 8 (x.setWidth (8*8))) =
      bytes a (patch s (a.physical ptr) 8 (x.setWidth (8*8))) := bytes_mem_congr (by rfl)
  rw [eq,store_bytes e fit ok]
  simp [written]

theorem wide (e : Loaded l a) (p : At (a := a) l s (putBegin k + 42))
    (q : Three s (a.b.atByte off) (srcBase a.b) 8)
    (align : (a.b.atByte off).toNat % 8 = 0) (wire : Encoded .linuxRV a.b k (bytes a s))
    (fit : a.b.start + off + (k.encoded a.b).length ≤ 1184) (full : (k.encoded a.b).length = 8) :
    ∃ t, Runs a (wideLog a.b k off) s t ∧ At (a := a) l t (putBegin k + 46) ∧
      Three t (a.b.atByte off) (srcBase a.b) 8 ∧ Steady s t ∧
      (HasWord s 14 8 → HasWord t 14 8) ∧ Placed (bytes a s) (bytes a t) (a.b.atByte off) (k.encoded a.b) := by
  have g := e.geometry
  have ptr : inside a.b.wire (a.b.atByte off) 8 := by
    rw [byteAddr]
    exact inside_offset g.wire (d := a.b.start+off) (by change _ ≤ 1184;omega) (by decide)
  have allow : canWrite a.b (a.b.atByte off) 8 := ⟨by decide,align,.inr (.inr (.inl ptr))⟩
  have read := (srcOK g).1
  let val := mappedBytes (mapping a s) (srcBase a.b) 8
  obtain ⟨rr,pu⟩ := one_load8 e p (moveSite42 k).1 (decodeMove42 e p) (src := 11) (dst := 15)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ q.src 0 (moveEnc42 k) _ (BitVec.add_zero _)
    read (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [(moveSite42 k).2] at pu
  let u := regStep l.actualEntry (putBegin k + 42) s 15 val
  change At (a := a) l u (putBegin k + 44) at pu
  have data : HasWord u 15 val := word_set (validReg _ (by decide)) _
  have qu : Three u (a.b.atByte off) (srcBase a.b) 8 := q.move (by decide)
  have st : Steady s u := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  obtain ⟨rw0,pt⟩ := one_store8 e pu (moveSite44 k).1 (decodeMove44 e pu) (base := 10) (src := 15)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ qu.dst data 0 (moveEnc44 k)
    (BitVec.add_zero _) allow align
  rw [(moveSite44 k).2] at pt
  have run := rr.append rw0
  rw [atMove42,atMove44,q.see11,reg10 qu.dst] at run
  refine ⟨_,?_,pt,qu.store,st.store,fun z => (z.regKeep (by decide)).storeKeep,?_⟩
  · rw [wideLog,e.located.entry]
    exact run
  · have stored := wordStore e u (putBegin k + 44) allow (subvalid g.wire ptr) val
    have mem : bytes a u = bytes a s := moveMem a s _ _ _ _
    rw [mem] at stored
    rw [stored]
    exact copiedWord g wire fit full val (mapped_readLE _ _ _ _ (srcOK g).2)

end Quic.PacketBuild.RISCV64
