import Expected.QuicOnClientHelloRISCV64OctetWordImage
import Proofs.QuicOnClientHelloSlots
import Proofs.QuicOnClientHelloBytePrep
import Proofs.QuicOnClientHelloRISCV64OctetExecute

noncomputable section
namespace Quic.OnClientHello.RISCV64.Octet
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.Rd8 (relativeAddress)
open Quic.Baseline (Region)
open Quic.RISCV64.WordRAM

private theorem byteSlotAddress (b : Buffers) (i : Nat) :
    Rd8.relativeAddress (slot .linuxRV b 0) i = slot .linuxRV b i :=
  slot_address _ _ _

theorem decoderEdge (e : Loaded l a) (k : ByteField) :
    (a.calls (decoderSite k)).actualCall = a.b.entry + BitVec.ofNat 64 (callOffset k) ∧
    (Region.mk (a.calls (decoderSite k)).actualCall 6).Valid := by
  have eq := resumeAddress e k
  have off : (a.calls (decoderSite k)).actualCall + 4 = a.b.entry + BitVec.ofNat 64 (callOffset k + 4) := by
    exact eq
  have addr : (a.calls (decoderSite k)).actualCall = a.b.entry + BitVec.ofNat 64 (callOffset k) := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at off
    exact (show ∀ x y z : Address, x + z = y + z → x = y from by intros;bv_omega) _ _ _ off
  refine ⟨addr,?_⟩
  rw [addr]
  exact subvalid e.geometry.code (inside_offset e.geometry.code (d := callOffset k) (w := 6)
    (by change _ ≤ 1482;cases k <;> decide) (by decide))

def decoderCall (a : Invocation) (k : ByteField) (s : RAMMachine) : Quic.Rd8.RISCV64.Call :=
  ⟨s,a.b.child .rd8,slot .linuxRV a.b 0,slot .linuxRV a.b 8,
   slot .linuxRV a.b 16,a.b.fp .linuxRV,resume k a.b⟩

theorem certifyByte (e : Loaded l a) (z : DecoderImage a) (k : ByteField)
    (f : CallFrame a s) (pc : s.regs.get? .PC = some (a.b.child .rd8))
    (sp : HasWord s 2 (a.b.fp .linuxRV)) (arg : HasWord s 10 (slot .linuxRV a.b 0))
    (cap : HasWord s 11 (slot .linuxRV a.b 8)) (out : HasWord s 12 (slot .linuxRV a.b 16))
    (len : mappedBytes (mapping a s) (slot .linuxRV a.b 8) 8 = 1)
    (ret : s.regs.get? .x1 = some (resume k a.b)) :
    ∃ c : Quic.Rd8.RISCV64.Context, c.p = decoderCall a k s ∧
      c.map = mapping a s ∧ c.footprint = a.footprint ∧ c.physical = a.physical c.p.output ∧
      Quic.Rd8.RISCV64.LoadedEntry (a.calls (decoderSite k)) ⟨c,s⟩ := by
  have g := e.geometry
  have fr := f.platform
  obtain ⟨scope,res⟩ := z.image s fr
  obtain ⟨wire,count,result,io,co⟩ := g.byteDecoder
  have code := g.decoderCode z.code z.apart
  have child := childBase e k
  have aligned : (a.b.child .rd8).toNat % 4 = 0 := by
    rw [child,(a.calls _).entryIdentity,(e.link _).1,(e.link _).2.2,l.elfFixed (by simp)]
    cases k <;> decide +kernel
  have target : Sail.BitVec.access (resume k a.b) 0 = 0#1 := by
    rw [resume,e.located.entry]
    exact address_aligned e (callOffset k + 4) (by cases k <;> decide)
  have codeAt (i : Nat) (hi : i ∈ Quic.Rd8.RISCV64.offsets) :
      Sail.BitVec.access (relativeAddress (a.b.child .rd8) i) 0 = 0#1 := by
    have even : i % 2 = 0 := by
      simp only [Quic.Rd8.RISCV64.offsets,List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    apply halfword_aligned_of_toNat
    rw [relativeAddress,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have grant : canRead a.b (slot .linuxRV a.b 8) 8 :=
    ⟨by decide,count.1,.inr (.inr (.inl (subinside (Geometry.scratchStack _ _)
      (g.slotInside (i := 8) (by decide) (by decide)))))⟩
  obtain ⟨tr,rd,mask,_⟩ := e.reads _ fr _ _ grant
  have available (i : Nat) (hi : i < 1) :
      let v := relativeAddress (slot .linuxRV a.b 0) i
      OrdinaryRead (mapping a s) s v 1 (.Load .Data) ∧
      (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s := by
    rw [byteSlotAddress]
    have permit : canRead a.b (slot .linuxRV a.b i) 1 :=
      ⟨by decide,Nat.mod_one _,.inr (.inr (.inl (subinside (Geometry.scratchStack _ _)
        (g.slotInside (i := i) (by omega) (by decide)))))⟩
    obtain ⟨tx,data,clear,_⟩ := e.reads _ fr _ _ permit
    exact ⟨⟨⟨_,tx,data⟩⟩,clear⟩
  have write := (wordSlot g (d := 128) (by decide) (by decide)).1
  obtain ⟨misa,super,machine,priv,_⟩ := e.live _ fr
  obtain ⟨status,mode,st,mp,translation⟩ := e.translation _ fr.regs
  have short : (Region.mk (a.b.child .rd8) Quic.Rd8.RISCV64.bytes.length).Valid := by
    have h := z.code
    change (a.b.child .rd8).toNat + 24 ≤ 2^64 at h
    change (a.b.child .rd8).toNat + 22 ≤ 2^64
    omega
  let ctx : Quic.Rd8.RISCV64.Context := {
    p := decoderCall a k s
    map := mapping a s
    footprint := a.footprint
    scope := scope
    platform := res.platform
    wordPlatform := res.wordRAM
    physical := a.physical (slot .linuxRV a.b 16)
    pc := pc
    input := arg
    count := cap
    output := out
    sp := sp
    ra := ret
    stack := g.fp_aligned
    target := target
    misa := misa
    supervisor := super
    machine := machine
    privilege := priv
    mstatus := ⟨status,st,mp⟩
    mode := ⟨mode,translation⟩
    inputExtent := by simp only [decoderCall,len];exact wire
    countExtent := count
    outputExtent := result
    codeExtent := short
    separateCode := fun i hi j hj => code i hi j (Nat.lt_trans hj (show Quic.Rd8.RISCV64.bytes.length < 24 by decide))
    separateInput := by simp only [decoderCall,len];exact io
    separateCount := co
    codeAligned := codeAt
    codeScope := res.codeScope
    code := res.code
    countScope := res.countScope
    countReadable := ⟨⟨_,tr,rd⟩⟩
    countUnmasked := mask
    wireScope := fun _ => res.wireScope
    wireReadable := fun _ i hi => (available i hi).1
    wireUnmasked := fun _ i hi => (available i hi).2
    writable := e.words _ fr _ write
    physicalSeparate := by
      intro i hi
      have apart := e.writesApart _ _ write i hi
      rw [e.writeLinear _ _ write i hi] at apart
      exact apart
  }
  refine ⟨ctx,rfl,rfl,rfl,rfl,⟨rfl,child,aligned,?_,(decoderEdge e k).2,z.code,res.padding,code⟩⟩
  exact (resumeAddress e k).symm

end Quic.OnClientHello.RISCV64.Octet
