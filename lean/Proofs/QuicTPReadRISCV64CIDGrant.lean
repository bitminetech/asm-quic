import Proofs.QuicTPReadRISCV64CIDBinding
import Proofs.QuicTPReadCIDAccess

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 700000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}


open Quic.RISCV64.WordRAM

structure CIDGrant (a : Invocation) : Prop where
  code : ∀ k, CIDCode .linuxRV a.b (cidTail a.b) (cidResume k a.b)
  image : ∀ s, CallFrame a s → ∀ i : Quic.CidIs.RISCV64.Site,
    InitialFetchGranules (mapping a s) s (Quic.Equal.address (a.b.child .cid) i.off) i.lo i.hi
  tail : ∀ s, CallFrame a s → ∀ i ∈ Quic.Equal.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (Quic.Equal.address (cidTail a.b) i)
      (Quic.Equal.RISCV64.halfword i) (Quic.Equal.RISCV64.halfword (i+2))
  stable : ∀ s, CallFrame a s → ∀ k,
    StableOrdinaryRAM s (mapping a s) (cidFootprint a) (Quic.CidIs.RISCV64.scope (nativeArgs a.b k))
  words : ∀ s, CallFrame a s → StableWordRAM s (cidFootprint a)
  tailRAM : ∀ s, CallFrame a s → ∀ k,
    let args := nativeArgs a.b k
    Quic.CidIs.RISCV64.compares args (mapping a s) →
    ∀ t, ProtectedFrame (cidFootprint a) s t →
      StableOrdinaryRAM t (mapping a s) (cidFootprint a)
        (Quic.Equal.RISCV64.scope (args.equalKey (mapping a s))) ∧
      StableWordRAM t (cidFootprint a)

theorem cidRead (e : Loaded l a) (f : CallFrame a s) {x : Address} {n : Nat}
    (ok : canRead a.b x n) : Quic.Equal.RISCV64.ReadGrant (mapping a s) s x n := by
  obtain ⟨status,mode,csr,mp,user⟩ := e.translation s f.platform.regs
  obtain ⟨place,read,unmask,_⟩ := e.reads s f.platform x n ok
  exact ⟨unmask,⟨_,csr,mp⟩,(e.live _ f.platform).2.2.2.1,⟨mode,user⟩,
    ⟨_,place,read⟩⟩

theorem cidWrite (e : Loaded l a) (f : CallFrame a s) (k : Identity) :
    let out := (nativeArgs a.b k).output
    OrdinaryWordWrite s out (a.physical out) ∧
      ∀ i < 8, ¬ cidFootprint a (Quic.Equal.address (a.physical out) i).toNat := by
  have ok := wordSlot (a := a) e.geometry (d := 168) (by decide) (by decide)
  exact ⟨e.words s f.platform _ ok.1,fun i hi bad => bad i hi rfl⟩

theorem cidAddresses (e : Loaded l a) (k : Identity) :
    let args := nativeArgs a.b k
    args.entry.toNat % 4 = 0 ∧ args.tailEntry.toNat % 4 = 0 ∧
    Sail.BitVec.access args.resume 0 = 0#1 := by
  obtain ⟨linked,placed,target,ret⟩ := cidBinding e k
  have slide := (cidCall a k).elfFixed (by simp)
  dsimp only [nativeArgs]
  rw [← placed,← target,← ret,(cidCall a k).entryIdentity,linked,slide,
    (cidCall a k).callIdentity,slide]
  have link : (cidCall a k).linkedCall = (callSite (cidSite k)).edge.site := (e.link _).2.1
  rw [link]
  cases k <;> decide +kernel

end Quic.TPRead.RISCV64
