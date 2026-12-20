import Expected.QuicOnClientHelloRISCV64ProtocolImage
import Proofs.QuicOnClientHelloRISCV64ExecuteProtocol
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
open Quic.AlpnLibp2p.RISCV64 (key read readScope)
open Quic.AlpnLibp2p (region)

theorem protocolCell (e : Loaded l a) (v : Address)
    (out : ¬ (region (slot .linuxRV a.b 8) 8).Contains v) :
    protocolFootprint a (a.physical v).toNat := by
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

theorem certifyProtocol (e : Loaded l a) (z : ProtocolImage a)
    (f : CallFrame a s) (pc : s.regs.get? .PC = some (a.b.child .alpn))
    (sp : HasWord s 2 (a.b.fp .linuxRV))
    (arg : HasWord s 10 a.b.stage) (cap : HasWord s 11 (slot .linuxRV a.b 0))
    (out : HasWord s 12 (slot .linuxRV a.b 8))
    {payload : Wire} (len : payload.length ≤ 4080)
    (count : wordAt (bytes a s) (slot .linuxRV a.b 0) = BitVec.ofNat 64 payload.length)
    (ret : s.regs.get? .x1 = some (a.b.entry + 1280))
    (copied : Copied a.b (bytes a s) payload payload.length) :
    AlpnLibp2p.RISCV64.Loaded (a.calls (protocolSite .linuxRV)) (protocolState a s) ∧
    key (a.calls (protocolSite .linuxRV)) (protocolState a s) =
      protocolPublic .linuxRV a.b payload := by
  have g := e.geometry
  have base := protocolBase e.located
  have id := protocolIdentity e.link
  have back := (protocolAddresses e.located e.link e.incoming.1).2
  have far := protocolOutside e.located e.link e.incoming.1
  have fr := f.platform
  have geometry := g.protocol payload len z.code z.apart
  have countOk := g.slotValid (i := 0) (n := 8) (by decide) (by decide)
  have small : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sizeArg : read (protocolState a s) (slot .linuxRV a.b 0) = BitVec.ofNat 64 payload.length :=
    (mappedWord (a := a) (s := s) countOk rfl).trans count
  have bytesArg := copied.slice (mapping a s).byteAt (by
    intro v
    rw [bytes,mappedBytesView,if_pos v.isLt,BitVec.ofNat_toNat]
    apply UInt8.toBitVec_inj.mp
    exact BitVec.ofNat_toNat 8 _)
  have r2 : AlpnLibp2p.RISCV64.reg (protocolState a s).cpu .x2 = a.b.fp .linuxRV :=
    reg2 sp
  have r10 : AlpnLibp2p.RISCV64.reg (protocolState a s).cpu .x10 = a.b.stage := by
    change s.regs.get? .x10 = some a.b.stage at arg
    simp [protocolState,AlpnLibp2p.RISCV64.reg,arg]
  have r11 : AlpnLibp2p.RISCV64.reg (protocolState a s).cpu .x11 = slot .linuxRV a.b 0 := by
    change s.regs.get? .x11 = some (slot .linuxRV a.b 0) at cap
    simp [protocolState,AlpnLibp2p.RISCV64.reg,cap]
  have r12 : AlpnLibp2p.RISCV64.reg (protocolState a s).cpu .x12 = slot .linuxRV a.b 8 := by
    change s.regs.get? .x12 = some (slot .linuxRV a.b 8) at out
    simp [protocolState,AlpnLibp2p.RISCV64.reg,out]
  have keyEq : key (a.calls (protocolSite .linuxRV)) (protocolState a s) =
      protocolPublic .linuxRV a.b payload := by
    simp only [key,r2,r10,r11,r12,sizeArg,small,← base,back]
    change AlpnLibp2p.Public.mk _ _ _ _ _ _ payload.length
      (AlpnLibp2p.slice (mapping a s).byteAt a.b.stage payload.length) = _
    rw [bytesArg,protocolPublic,show BitVec.ofNat 64 Quic.Put24.Contract.Profile.linuxRV.stack = 0 by rfl,
      show a.b.fp .linuxRV - (0 : Address) = a.b.fp .linuxRV by simp]
  have aligned : (a.calls (protocolSite .linuxRV)).actualEntry.toNat % 4 = 0 := by
    rw [(a.calls _).entryIdentity,id.1,(e.link _).2.2,l.elfFixed (by simp)]
    decide +kernel
  have returnAlign : (a.b.entry + 1280).toNat % 2 = 0 := by
    have := e.aligned
    rw [BitVec.toNat_add];change (a.b.entry.toNat + 1280) % 2^64 % 2 = 0;omega
  obtain ⟨misa,super,machine,priv,_⟩ := e.live _ fr
  obtain ⟨status,_,st,mp,_⟩ := e.translation _ fr.regs
  have write : canWrite a.b (slot .linuxRV a.b 8) 8 :=
    (wordSlot g (d := 120) (by decide) (by decide)).1
  refine ⟨⟨id,by rw [← base];exact pc,by rw [back];exact ret,aligned,
    by rw [back];exact returnAlign,?_,far,by rw [r2];exact g.fp_aligned,?_,
    by rw [keyEq];exact geometry,?_,misa,super,machine,⟨status,st,mp⟩,priv,?_,?_,?_,?_,?_,?_⟩,keyEq⟩
  · rw [back];exact e.executable _ (g.site (d := 1280) (by change 1280 < 1482;decide))
  · intro r hr
    apply f.present
    apply e.registers
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [← base]
    intro i hi
    obtain ⟨data,foot⟩ := z.image _ fr i hi
    refine ⟨data,?_⟩
    intro j hj eq
    have away := e.writesApart _ _ write j hj
    rw [e.writeLinear _ _ write j hj] at away
    exact away (eq ▸ foot)
  · intro t ctrl
    obtain ⟨_,mode,_,_,ok⟩ := e.translation t
      (fun r hr => (fr.regs r hr).trans (ctrl r (fun h => hr (.inl (.inl h)))))
    exact ⟨mode,ok⟩
  · rw [← base];exact z.fetch s fr
  · rw [keyEq]
    intro t frame v n scope
    have permit : canRead a.b v n ∧ ∀ i < n, protocolFootprint a (a.physical (v + BitVec.ofNat 64 i)).toNat := by
      rcases scope with ⟨rfl,rfl⟩|⟨rfl,h⟩
      · have fits := g.slotInside (i := 0) (n := 8) (by decide) (by decide)
        refine ⟨⟨by decide,geometry.countAligned,.inr (.inr (.inl
          (subinside (Geometry.scratchStack _ _) fits)))⟩,?_⟩
        intro i hi
        exact protocolCell e _ (fun hit => geometry.separatedCount _ hit
          (offset_in countOk (a := slot .linuxRV a.b 0) (w := 8) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi))
      · change (region a.b.stage payload.length).Contains v at h
        have fit : inside (region a.b.stage payload.length) v 1 := ⟨h.1,h.2⟩
        have full : inside a.b.staging v 1 := by
          simp only [inside,region,Buffers.staging] at fit ⊢;omega
        refine ⟨⟨by decide,Nat.mod_one _,.inr (.inr (.inr (.inl full)))⟩,?_⟩
        intro i hi
        exact protocolCell e _ (fun hit => geometry.separatedSpan _ hit (offset_in geometry.spanValid fit hi))
    obtain ⟨tr,rd,_⟩ := e.reads _ fr _ _ permit.1
    exact z.stableRead s fr t frame _ _ permit.1 permit.2 ⟨⟨_,tr,rd⟩⟩
  · rw [keyEq]
    exact fun t frame => (z.stableWord _ fr).wordFrom t _ _ frame (e.words s fr _ write)
  · rw [keyEq]
    intro j hj
    exact ⟨e.writeLinear _ _ write j hj,fun no => no j hj rfl⟩
  · rw [keyEq]
    intro v miss j hj eq
    exact protocolCell e v miss j hj (congrArg BitVec.toNat eq)

end Quic.OnClientHello.RISCV64
