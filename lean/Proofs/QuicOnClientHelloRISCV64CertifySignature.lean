import Proofs.QuicOnClientHelloSignatureCaller
import Expected.QuicOnClientHelloRISCV64SignatureImage
import Proofs.QuicOnClientHelloRISCV64ExecuteSignature
import Proofs.QuicOnClientHelloRISCV64Invoke

noncomputable section
namespace Quic.OnClientHello.RISCV64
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

open Quic.RISCV64.WordRAM
open Quic.TPRead (Wire)
open Quic.StreamFree.Registered (subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.SigalgsOk.RISCV64 (key word Guest ReadGrant)
open Quic.SigalgsOk (region)

theorem signatureCell (e : Loaded l a) (v : Address)
    (out : ¬ (region (slot .linuxRV a.b 8) 8).Contains v) :
    signatureFootprint a (a.physical v).toNat := by
  obtain ⟨w,_⟩ := wordSlot (a := a) e.geometry (d := 120) (by decide) (by decide)
  change canWrite a.b (slot .linuxRV a.b 8) 8 at w
  intro j hj equal
  have same : a.physical (slot .linuxRV a.b 8 + BitVec.ofNat 64 j) = a.physical v := by
    rw [e.writeLinear _ _ w j hj]
    exact BitVec.eq_of_toNat_eq equal.symm
  have eq := e.writeInjective _ _ _ w j hj same
  apply out
  rw [← eq]
  exact offset_in (e.geometry.slotValid (i := 8) (n := 8) (by decide) (by decide))
    (a := slot .linuxRV a.b 8) (w := 8) ⟨Nat.le_refl _,Nat.le_refl _⟩ hj

theorem certifySignature (e : Loaded l a) (z : SignatureImage a)
    (f : CallFrame a s) (pc : s.regs.get? .PC = some (a.b.child .signature))
    (sp : HasWord s 2 (a.b.fp .linuxRV))
    (arg : HasWord s 10 a.b.stage) (cap : HasWord s 11 (slot .linuxRV a.b 0))
    (out : HasWord s 12 (slot .linuxRV a.b 8))
    {payload : Wire} (len : payload.length ≤ 4080)
    (count : wordAt (bytes a s) (slot .linuxRV a.b 0) = BitVec.ofNat 64 payload.length)
    (ret : s.regs.get? .x1 = some (a.b.entry + 1214))
    (copied : Copied a.b (bytes a s) payload payload.length) :
    SigalgsOk.RISCV64.Loaded (a.calls (signatureSite .linuxRV)) (signatureState a s) ∧
    key (a.calls (signatureSite .linuxRV)) (signatureState a s) =
      signaturePublic .linuxRV a.b payload := by
  have g := e.geometry
  have base := signatureBase e.located
  have id := signatureIdentity e.link
  have back := (signatureAddresses e.located e.link e.incoming.1).2
  have far := signatureOutside e.located e.link e.incoming.1
  have fr := f.platform
  have geometry := g.signature payload len z.code z.apart
  have countOk := g.slotValid (i := 0) (n := 8) (by decide) (by decide)
  have small : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sizeArg : Quic.SigalgsOk.RISCV64.word (signatureState a s) (slot .linuxRV a.b 0) = BitVec.ofNat 64 payload.length :=
    (mappedWord (a := a) (s := s) countOk rfl).trans count
  have bytesArg := copied.signatureSlice (mapping a s).byteAt (by
    intro v
    rw [bytes,mappedBytesView,if_pos v.isLt,BitVec.ofNat_toNat]
    apply UInt8.toBitVec_inj.mp
    exact BitVec.ofNat_toNat 8 _)
  have sizeEq : (signatureState a s).count = payload.length :=
    (congrArg BitVec.toNat sizeArg).trans small
  have keyEq : key (a.calls (signatureSite .linuxRV)) (signatureState a s) =
      signaturePublic .linuxRV a.b payload := by
    unfold key Quic.SigalgsOk.RISCV64.input
    rw [sizeEq,← base,back]
    change SigalgsOk.Public.mk _ _ _ _ _ _ payload.length
      (SigalgsOk.slice (mapping a s).byteAt a.b.stage payload.length) = _
    rw [bytesArg,signaturePublic,show BitVec.ofNat 64 Quic.Put24.Contract.Profile.linuxRV.stack = 0 by rfl,
      show a.b.fp .linuxRV - (0 : Address) = a.b.fp .linuxRV by simp]
    rfl
  have aligned : (a.calls (signatureSite .linuxRV)).actualEntry.toNat % 4 = 0 := by
    rw [(a.calls _).entryIdentity,id.1,(e.link _).2.2,l.elfFixed (by simp)]
    decide +kernel
  have returnAlign : (a.b.entry + 1214).toNat % 2 = 0 := by
    have := e.aligned
    rw [BitVec.toNat_add];change (a.b.entry.toNat + 1214) % 2^64 % 2 = 0;omega
  obtain ⟨misa,super,machine,priv,_⟩ := e.live _ fr
  obtain ⟨status,_,st,mp,_⟩ := e.translation _ fr.regs
  have write : canWrite a.b (slot .linuxRV a.b 8) 8 :=
    (wordSlot g (d := 120) (by decide) (by decide)).1
  have caller : SigalgsOk.LoadedCaller (a.calls (signatureSite .linuxRV)) (mappedRead a.physical s) := by
    apply signatureCaller g e.located e.link e.incoming.1
    intro i hi
    rw [← e.wrapper i hi]
    unfold mappedRead
    rw [f.ram (a.physical (a.b.entry + BitVec.ofNat 64 i)).toNat (e.protectedCode _ (.inl (g.site hi)))]
  have grant : ∀ t, ProtectedFrame (signatureFootprint a) s t → ∀ v n,
      canRead a.b v n →
      (∀ i < n, signatureFootprint a (a.physical (v + BitVec.ofNat 64 i)).toNat) →
      ReadGrant (signatureState a s) t v n := by
    intro t frame v n permit foot
    obtain ⟨tr,rd,_⟩ := e.reads _ fr _ _ permit
    obtain ⟨read,mask⟩ := z.stableRead s fr t frame _ _ permit foot ⟨⟨_,tr,rd⟩⟩
    exact ⟨mask,read⟩
  refine ⟨⟨id,caller,by rw [keyEq];exact geometry,by rw [← base];exact pc,
    by rw [back];exact ret,sp,arg,cap,out,priv,⟨status,st,mp⟩,?_,misa,super,machine,aligned,
    g.fp_aligned,by rw [back];exact returnAlign,?_,far,?_,?_,?_,?_,?_,?_,?_⟩,keyEq⟩
  · intro t ctrl
    obtain ⟨_,mode,_,_,ok⟩ := e.translation t
      (fun r hr => (fr.regs r hr).trans (ctrl r (fun h => hr (.inl (.inl h)))))
    exact ⟨mode,ok⟩
  · rw [back];exact e.executable _ (g.site (d := 1214) (by change 1214 < 1482;decide))
  · rw [← base];exact z.fetch s fr
  · intro t frame
    have fits := g.slotInside (i := 0) (n := 8) (by decide) (by decide)
    apply grant t frame (slot .linuxRV a.b 0) 8
      ⟨by decide,geometry.countAligned,.inr (.inr (.inl (subinside (Geometry.scratchStack _ _) fits)))⟩
    intro i hi
    exact signatureCell e _ (fun hit => geometry.separatedCount _ hit
      (offset_in countOk (a := slot .linuxRV a.b 0) (w := 8) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi))
  · intro t frame j hj
    rw [sizeEq] at hj
    have fit := (g.stage_byte (Nat.lt_of_lt_of_le hj len)).1
    apply grant t frame (plus a.b.stage j) 1 ⟨by decide,Nat.mod_one _,.inr (.inr (.inr (.inl fit)))⟩
    intro i hi
    exact signatureCell e _ (fun hit => g.workApart _ (submem (Geometry.scratchStack _ _)
      (submem (g.slotInside (i := 8) (n := 8) (by decide) (by decide)) hit))
      (offset_in g.staging fit hi))
  · exact fun t frame => (z.stableWord _ fr).wordFrom t _ _ frame (e.words s fr _ write)
  · exact e.writeLinear _ _ write
  · exact fun j hj no => no j hj rfl
  · intro v miss j hj eq
    exact signatureCell e v miss j hj (congrArg BitVec.toNat eq)

end Quic.OnClientHello.RISCV64
