import Proofs.QuicTPReadRISCV64CIDGrant
import Proofs.QuicCidIsRISCV64Baseline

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
set_option maxHeartbeats 4000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}


open Quic.RISCV64.WordRAM

theorem cidCountGrant (e : Loaded l a) (f : CallFrame a s) :
    Quic.Equal.RISCV64.ReadGrant (mapping a s) s (cell .linuxRV a.b (countOffset .linuxRV)) 8 :=
  cidRead e f ⟨.inr (.inr (.inr rfl)),e.geometry.cellAligned (by decide) (by decide),
    .inr (.inr (e.geometry.frameRead (by decide) (by decide)))⟩

theorem cidEqualGrant (e : Loaded l a) (z : CIDGrant a) (f : CallFrame a s) (k : Identity)
    (cmp : Quic.CidIs.RISCV64.compares (nativeArgs a.b k) (mapping a s)) :
    Quic.Equal.RISCV64.Grant ((nativeArgs a.b k).equalKey (mapping a s))
      (mapping a s) a.physical (cidFootprint a) s := by
  let args := nativeArgs a.b k
  let n := (mappedBytes (mapping a s) args.n 8).toNat
  have small : n ≤ 20 := cmp.2
  have loan := e.geometry.cidLeases k (z.code k) n n
  have tail := tailLoans loan ⟨rfl,small⟩
  obtain ⟨_,aligned,ret⟩ := cidAddresses e k
  obtain ⟨misa,sup,mach,user,_⟩ := e.live s f.platform
  obtain ⟨write,apart⟩ := cidWrite e f k
  have stable := z.tailRAM s f k cmp s ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨⟨[],tail⟩,stable.1,stable.2,misa,sup,mach,user,aligned,ret,
    z.tail s f,cidCountGrant e f,?_,?_,write,apart⟩
  · intro i hi
    have lt : i < 20 := Nat.lt_of_lt_of_le hi small
    exact cidRead e f ⟨.inl rfl,Nat.mod_one _,.inr (.inr (e.geometry.cidFirst lt))⟩
  · intro i hi
    have lt : i < 20 := Nat.lt_of_lt_of_le hi small
    exact cidRead e f ⟨.inl rfl,Nat.mod_one _,.inl (e.geometry.cidSecond k lt)⟩

theorem CIDArrived.certify (h : CIDArrived a s k cur last wire v q)
    (e : Loaded l a) (z : CIDGrant a)
    (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20) :
    Quic.CidIs.RISCV64.BaselineEntry (cidCall a k) (cidGuest a s) := by
  have g := e.geometry
  have key := h.keyEq e allowed small
  obtain ⟨linked,placed,target,ret⟩ := cidBinding e k
  have loan := g.cidLeases k (z.code k) v.length (k.expected (peerContext a)).length
  obtain ⟨misa,sup,mach,user,_⟩ := e.live s h.frame.platform
  obtain ⟨aligned,_,even⟩ := cidAddresses e k
  obtain ⟨write,apart⟩ := cidWrite e h.frame k
  have ok := (wordSlot (a := a) g (d := 168) (by decide) (by decide)).1
  have linear := e.writeLinear _ _ ok
  refine ⟨?_,?_,⟨[],by rw [key];exact loan⟩,fun _ _ _ _ => rfl,?_,?_⟩
  · rw [h.argsEq e]
    refine ⟨linked,placed.symm,target.symm,ret.symm,h.pc,h.ptr,h.sizePtr,h.record,h.output,
      h.sp,h.returning,(z.code k).primary,aligned,loan.countAligned,loan.extentAligned,
      z.image s h.frame,cidCountGrant e h.frame,?_,z.stable s h.frame k,misa,sup,mach,user,even,
      loan.outputAligned,write,z.words s h.frame,apart,z.tailRAM s h.frame k,
      cidEqualGrant e z h.frame k⟩
    exact cidRead e h.frame ⟨.inr (.inr (.inr rfl)),loan.extentAligned,.inl (g.cidWord k)⟩
  · rw [key];exact g.child_aligned
  · rw [key];exact linear
  · rw [key]
    intro x ne i hi eq
    apply ne i hi
    symm
    apply e.writeInjective _ _ _ ok i hi
    exact (linear i hi).trans (BitVec.eq_of_toNat_eq eq.symm)

theorem CIDArrived.iff_observed (h : CIDArrived a s k cur last wire v q)
    (e : Loaded l a) : cidReturn a s t ↔
      ∃ es, Quic.CidIs.RISCV64.observes (cidCall a k) (cidGuest a s) es {cidGuest a s with cpu := t} := by
  obtain ⟨_,placed,target,ret⟩ := cidBinding e k
  have pc : (Quic.CidIs.RISCV64.key (cidCall a k) (cidGuest a s)).resume = cidResume k a.b := ret
  simp only [cidReturn,h.returning,Option.some.injEq,exists_eq_left',Quic.CidIs.RISCV64.observes,
    pc,h.argsEq e]
  constructor
  · rintro ⟨xs,run,back,apart⟩
    exact ⟨xs,run,back,⟨rfl,rfl,rfl⟩,apart⟩
  · rintro ⟨xs,run,back,_,apart⟩
    exact ⟨xs,run,back,apart⟩

end Quic.TPRead.RISCV64
