import Proofs.QuicTPReadRISCV64CommitSites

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
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



def Outside (a : Invocation) (m : Bytes) : Prop :=
  ∀ x : Address, untouched .linuxRV a.b x → m x.toNat = bytes a a.initial x.toNat

theorem Outside.store {m t : Bytes} {d : Nat} {w : Address} (h : Outside a m) (g : Geometry .linuxRV a.b)
    (fit : d+8 ≤ extent) (store : t = written m (fieldAddr a.b d) w) : Outside a t := by
  intro x hx
  have miss : ¬ (Quic.Baseline.Region.mk (fieldAddr a.b d) 8).Contains x :=
    fun hit => hx.1 (submem (g.connectionRead fit) hit)
  have away : ¬ ((fieldAddr a.b d).toNat ≤ x.toNat ∧ x.toNat < (fieldAddr a.b d).toNat+8) := by
    simp only [Quic.Baseline.Region.Contains] at miss
    omega
  rw [store,written,Quic.HeapAlloc.Write.apply,if_neg away]
  exact h x hx

structure PublishAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (orig : Bytes)
    (q : Pending) (j : Nat) : Prop where
  pc : At (a := a) l s off
  sp : HasWord s 2 (a.b.fp .linuxRV)
  conn : HasWord s 9 a.b.connection
  seen : HasWord s 21 (mask q.seen)
  base : HasWord s 5 (fieldAddr a.b 2040)
  outside : Outside a (bytes a s)
  mem : Publishing .linuxRV a.b (bytes a a.initial) orig (bytes a s) q (saved a.initial) j

def addressLog (b : Buffers) : List Event :=
  [⟨address b.entry 928,fetchWidth (address b.entry 928) 928,[]⟩]

theorem addressScope (e : Loaded l a) : Scoped .linuxRV a.b (addressLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 928)
    (by change 928 + _ ≤ 1088;have := (fw 928).2;omega) (fw 928).1 noAccess) ?_
  exact .empty

theorem beginPublication (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 928 a.b.stop [] q) :
    ∃ t, Route engine .linuxRV a.b c ((addressLog a.b).map Observation.step) s t ∧
      PublishAt l a t 932 (bytes a s) q 0 := by
  obtain ⟨step,pc⟩ := one_addi e h.pc (src := 9) (dst := 5) (by decide +kernel)
    (outputOpDecode0 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.conn 2040 rfl
  let t := regStep l.actualEntry 928 s 5 (fieldAddr a.b 2040)
  have path : Path engine .linuxRV a.b (addressLog a.b) s t := by
    rw [addressLog,e.located.entry];exact step.path
  exact ⟨t,.block path (addressScope e),pc,h.sp.regKeep (by decide),h.conn.regKeep (by decide),
    h.seen.regKeep (by decide),word_set (validReg _ (by decide)) _,
    (show Outside a (bytes a s) from fun v hv => h.mem.words.outside v hv.2),.start h.mem e.geometry⟩

theorem publishOps {j : Nat} (hi : j < 9) (s : RAMMachine) :
    let off := 932 + 6*j
    off ∈ rvSites ∧ off+2 ∈ rvSites ∧ instructionWidth off = 2 ∧ instructionWidth (off+2) = 4 ∧
      ((currentlyEnabled .Ext_Zca).run s = .ok true s →
        (decodeAt off).run s = .ok (.C_LDSP (BitVec.ofNat 6 (22+j),.Regidx 6)) s) ∧
      ((currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
        (decodeAt (off+2)).run s = .ok (.STORE (BitVec.ofNat 12 (8*j),.Regidx 6,.Regidx 5,8)) s) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel,by decide +kernel,rfl,rfl,outputOpDecode1 s,outputOpDecode2 s⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,rfl,outputOpDecode3 s,outputOpDecode4 s⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,rfl,outputOpDecode5 s,outputOpDecode6 s⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,rfl,outputOpDecode7 s,outputOpDecode8 s⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,rfl,outputOpDecode9 s,outputOpDecode10 s⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,rfl,outputOpDecode11 s,outputOpDecode12 s⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,rfl,outputOpDecode13 s,outputOpDecode14 s⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,rfl,outputOpDecode15 s,outputOpDecode16 s⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,rfl,outputOpDecode17 s,outputOpDecode18 s⟩

end Quic.TPRead.RISCV64
