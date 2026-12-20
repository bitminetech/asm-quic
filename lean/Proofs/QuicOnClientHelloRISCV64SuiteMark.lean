import Proofs.QuicOnClientHelloRISCV64SuiteCompare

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

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

variable {cur last mask : Address} {xs ys : Wire}

theorem ori (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ORI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v ||| sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_ori {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ORI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v ||| sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v ||| sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact ori _ imm _ dst v writes (stage_reads _ _ _ _ known has)

def markLog (b : Buffers) : List Event :=
  [⟨address b.entry 294,fetchWidth (address b.entry 294) 294,[]⟩,
   ⟨address b.entry 298,fetchWidth (address b.entry 298) 298,[]⟩]

theorem markScope (e : Loaded l a) : Scoped .linuxRV a.b (markLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 294)
    (by change 294 + _ ≤ 1482;have := (fw 294).2;omega) (fw 294).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 298)
    (by change 298 + _ ≤ 1482;have := (fw 298).2;omega) (fw 298).1 noAccess) ?_
  exact .empty

theorem markSuite (e : Loaded l a) (c : Children RAMMachine)
    (h : SuiteAt l a s cur last xs ys mask 294) :
    ∃ t, Route engine .linuxRV a.b c ((markLog a.b).map Observation.step) s t ∧
      SuiteAt l a t cur last xs ys (mask ||| 2) 224 := by
  have f := h.exit
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_ori e p0 (src := 21) (dst := 21)
    (by decide +kernel) (inst294 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ h.flags 2 rfl
  let u := regStep l.actualEntry 294 s 21 (mask ||| 2)
  change At (a := a) l u 298 at p1
  obtain ⟨r1,p2⟩ := one_jal e p1 (dest := 224) (by decide +kernel)
    (inst298 u (e.controls _ p1.frame).2.1) (-74) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 294) 294 s,observe (address l.actualEntry 298) 298 u] =
      markLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have w2 : HasWord u 2 (a.b.fp .linuxRV) := h.exit.sp.regKeep (by decide)
  have w9 : HasWord u 9 a.b.connection := h.conn.regKeep (by decide)
  have w20 : HasWord u 20 a.b.stop := h.limit.regKeep (by decide)
  have w26 : HasWord u 26 a.b.work := h.work.regKeep (by decide)
  have w18 : HasWord u 18 a.b.tls := h.tls.regKeep (by decide)
  have w25 : HasWord u 25 a.b.stateBase := h.base.regKeep (by decide)
  have w22 : HasWord u 22 0 := h.key.regKeep (by decide)
  have w24 : HasWord u 24 0 := h.group.regKeep (by decide)
  have w21 : HasWord u 21 (mask ||| 2) := word_set (validReg _ (by decide)) _
  have w10 : HasWord u 10 cur := h.cursor.regKeep (by decide)
  have w19 : HasWord u 19 last := h.bound.regKeep (by decide)
  have w23 : HasWord u 23 last := h.savedEnd.regKeep (by decide)
  exact ⟨_,.block path (markScope e),⟨p2,w2.jump,f.bank⟩,h.outside,h.window,
    w9.jump,w20.jump,w26.jump,w18.jump,w25.jump,w22.jump,w24.jump,w21.jump,w10.jump,w19.jump,w23.jump⟩

end Quic.OnClientHello.RISCV64
