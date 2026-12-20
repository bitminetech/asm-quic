import Proofs.QuicTPReadRISCV64OutputWord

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



theorem limitRound (e : Loaded l a) (c : Children RAMMachine) {j : Nat} (hi : j < 9)
    (h : PublishAt l a s (932+6*j) m q j) :
    ∃ t, Route engine .linuxRV a.b c ((limitPairLog a.b j).map Observation.step) s t ∧
      PublishAt l a t (932+6*(j+1)) m q (j+1) := by
  obtain ⟨u,r0,h0,x6⟩ := limitLoad e hi h
  have g := e.geometry
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  obtain ⟨_,site,_,width,_,dec⟩ := publishOps hi u
  let ptr := fieldAddr a.b (2040+8*j)
  have fit : 2040+8*j+8 ≤ extent := by unfold extent;omega
  have al := g.connectionAligned fit (by omega)
  have ok : canWrite a.b ptr 8 := ⟨by decide,al,.inl (g.connectionRead fit)⟩
  have addr : fieldAddr a.b 2040 + sign_extend (m := 64) (BitVec.ofNat 12 (8*j)) = ptr := by
    unfold ptr fieldAddr
    rw [BitVec.add_assoc]
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨run,pc⟩ := one_store8 e h0.pc (base := 5) (src := 6) site
    (dec (e.controls _ h0.pc.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ ptr h0.base x6 (BitVec.ofNat 12 (8*j)) rfl addr ok al
  rw [width,show 932+6*j+2+4=932+6*(j+1) by omega] at pc
  let t := storeStep l.actualEntry (932+6*j+2) u (a.physical ptr) 8
    ((BitVec.ofNat 64 (limitAt q.limits j)).setWidth (8*8))
  have path : Path engine .linuxRV a.b ((limitPairLog a.b j).drop 1) u t := by
    have log : [observe (address l.actualEntry (932+6*j+2)) (932+6*j+2) u] = (limitPairLog a.b j).drop 1 := by
      rw [← e.located.entry]
      have base : reg u .x5 = fieldAddr a.b 2040 := by
        have hb : u.regs.get? .x5 = some (fieldAddr a.b 2040) := h0.base
        simp [reg,hb]
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [observe,limitPairLog,base,fieldAddr,BitVec.add_assoc]
    rw [← log];exact run.path
  have full := r0.append path
  rw [List.take_append_drop] at full
  refine ⟨t,.block full (limitPairScope e hi),pc,h0.sp.storeKeep,h0.conn.storeKeep,h0.seen.storeKeep,
    h0.base.storeKeep,h0.outside.store g fit (slot_store e ⟨ok,g.connectionFit fit⟩),h0.mem.next g hi ?_⟩
  exact slot_store e ⟨ok,g.connectionFit fit⟩

def publishLog (b : Buffers) := addressLog b ++ copyLog (limitPairLog b) 0 9

theorem publishLimits (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 928 a.b.stop [] q) :
    ∃ t, Route engine .linuxRV a.b c ((publishLog a.b).map Observation.step) s t ∧
      PublishAt l a t 986 (bytes a s) q 9 := by
  obtain ⟨u,r0,h0⟩ := beginPublication e c h
  obtain ⟨t,r1,h1⟩ := rounds_run (cpu := engine) (p := .linuxRV) (b := a.b) (c := c)
    (limitPairLog a.b) (fun i t => PublishAt l a t (932+6 * i) (bytes a s) q i)
    9 (fun _ hi _ h => limitRound e c hi h) h0
  refine ⟨t,?_,h1⟩
  rw [publishLog,List.map_append];exact r0.append r1

end Quic.TPRead.RISCV64
