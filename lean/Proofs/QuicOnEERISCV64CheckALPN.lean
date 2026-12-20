import Proofs.QuicOnEEProtocolStore
import Proofs.QuicOnEERISCV64ExecuteProtocol
import Proofs.QuicOnEERISCV64ProtocolSites

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def checkLog (b : Buffers) : List Event :=
  [⟨address b.entry 272,fetchWidth (address b.entry 272) 272,[]⟩,
   ⟨address b.entry 274,fetchWidth (address b.entry 274) 274,[]⟩,
   ⟨address b.entry 276,fetchWidth (address b.entry 276) 276,[]⟩,
   ⟨address b.entry 278,fetchWidth (address b.entry 278) 278,[]⟩]

theorem checkScope (e : Loaded l a) : Scoped .linuxRV a.b (checkLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 272)
    (by change 272 + _ ≤ 388;have := (fw 272).2;omega) (fw 272).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 274)
    (by change 274 + _ ≤ 388;have := (fw 274).2;omega) (fw 274).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 276)
    (by change 276 + _ ≤ 388;have := (fw 276).2;omega) (fw 276).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 278)
    (by change 278 + _ ≤ 388;have := (fw 278).2;omega) (fw 278).1 noAccess) ?_
  exact .empty

open Quic.RISCV64.WordRAM

theorem alpnStore (e : Loaded l a) (ctrl : ControlsAgree s t) (v : Address)
    (store : t.mem = (patchWord s (a.physical (slot .linuxRV a.b 8)) v).mem) :
    ResidentFrame a.footprint s t ∧
    bytes a t = written (bytes a s) (slot .linuxRV a.b 8) v := by
  let dst := slot .linuxRV a.b 8
  have ok : canWrite a.b dst 8 ∧ dst.toNat + 8 ≤ 2^64 :=
    wordSlot e.geometry (d := 120) (by decide) (by decide)
  have f := resident_patchWord a.footprint s (a.physical dst) v (by
    intro i hi
    rw [← e.writeLinear _ _ ok.1 i hi]
    exact e.writesApart _ _ ok.1 i hi)
  refine ⟨⟨ctrl,fun i hi => ?_,fun i hi => ?_⟩,?_⟩
  · rw [store];exact f.ram i hi
  · rw [store];exact f.retains i hi
  · rw [show bytes a t = bytes a (patchWord s (a.physical dst) v) from bytes_mem_congr store]
    exact store_bytes (s := s) e ok.2 ok.1 v

theorem checkALPN (e : Loaded l a) (z : ProtocolImage a) (rest : Children RAMMachine)
    (h : Staged l a s cur payload xs q mark) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (protocolChildren a rest))
      ((checkLog a.b).map Observation.step ++
        [.nested .alpn (.inr (.inl (alpnLog a.b payload)))]) s t ∧
      LoopAt l a t 282 (endOf cur payload) xs q mark ∧
      wordAt (bytes a t) (slot .linuxRV a.b 8) = (AlpnLibp2p.reference payload).2 := by
  have g := h.stage.loop.scan
  have f := g.exit
  have target := (protocolAddresses e.located e.link e.incoming.1).1
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 0) (rhs := 6) (dst := 10) (by decide +kernel)
    (inst272 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.base rfl
  rw [show (0 : Address) + a.b.tls = a.b.tls by simp] at r0 p1
  let u1 := regStep l.actualEntry 272 s 10 a.b.tls
  change At (a := a) l u1 274 at p1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := f.sp.regKeep (by decide)
  have arg1 : HasWord u1 10 a.b.tls := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 2) (dst := 11)
    (by decide +kernel) (inst274 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 112 rfl
  let u2 := regStep l.actualEntry 274 u1 11 (slot .linuxRV a.b 0)
  change At (a := a) l u2 276 at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.regKeep (by decide)
  have cap2 : HasWord u2 11 (slot .linuxRV a.b 0) := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 2) (dst := 12)
    (by decide +kernel) (inst276 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp2 120 rfl
  let u3 := regStep l.actualEntry 276 u2 12 (slot .linuxRV a.b 8)
  change At (a := a) l u3 278 at p3
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.regKeep (by decide)
  have out3 : HasWord u3 12 (slot .linuxRV a.b 8) := word_set (validReg _ (by decide)) _
  have cap3 : HasWord u3 11 (slot .linuxRV a.b 0) := cap2.regKeep (by decide)
  have arg3 : HasWord u3 10 a.b.tls := by
    apply HasWord.regKeep _ (by decide)
    exact arg1.regKeep (by decide)
  have align : (a.b.child .alpn).toNat % 4 = 0 := by
    rw [protocolBase e.located,(a.calls _).entryIdentity,(e.link _).1,(e.link _).2.2,l.elfFixed (by simp)]
    decide +kernel
  have dest : (buffers a).entry + BitVec.ofNat 64 278 + sign_extend (m := 64) (122#21) =
      a.b.child .alpn := by rw [target,BitVec.add_assoc];rfl
  obtain ⟨r3,pc,fr,link⟩ := one_call e p3 (by decide +kernel) rfl
    (inst278 u3 (e.controls _ p3.frame).2.2) 122 rfl _ dest align
  let u4 := callStep l.actualEntry 278 (a.b.child .alpn) u3
  have path : Path engine .linuxRV a.b (checkLog a.b) s u4 := by
    unfold checkLog
    rw [e.located.entry]
    exact r0.path.append (r1.path.append (r2.path.append r3.path))
  have same : bytes a u4 = bytes a s := bytes_mem_congr rfl
  have count : wordAt (bytes a u4) (slot .linuxRV a.b 0) = 9 := by rw [same];exact h.stage.count
  have copied : Copied a.b (bytes a u4) payload 9 := by rw [same];exact h.stage.copied
  obtain ⟨cert,key⟩ := certifyProtocol (s := u4) e z fr pc (sp3.callKeep (by decide))
    (arg3.callKeep (by decide)) (cap3.callKeep (by decide)) (out3.callKeep (by decide))
    count link h.stage.size copied
  obtain ⟨t,run,back,ctrl,kept,mem⟩ := executeProtocol e rest payload h.stage.size cert key
  obtain ⟨resident,store⟩ := alpnStore e ctrl _ mem
  rw [same] at store
  obtain ⟨edit,value⟩ := protocolStore e.geometry store
  have atBack : At (a := a) l t 282 := by
    rw [e.located.entry] at back
    exact ⟨back,fr.trans resident kept⟩
  refine ⟨t,(Route.block path (checkScope e)).append run,loopChange e h.stage.loop edit.localChange atBack ?_,value⟩
  intro j val hj before
  have safe : ¬ ScratchRegister (xreg j) ∧ xreg j ≠ .x1 ∧ xreg j ≠ xreg 12 ∧
      xreg j ≠ xreg 11 ∧ xreg j ≠ xreg 10 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [xreg,ScratchRegister]
  obtain ⟨temp,ra,n12,n11,n10⟩ := safe
  have old : HasWord u4 j val := by
    apply HasWord.callKeep _ ra
    apply HasWord.regKeep _ n12
    apply HasWord.regKeep _ n11
    exact before.regKeep n10
  unfold HasWord at *
  rw [← ctrl _ temp]
  exact old

end Quic.OnEE.RISCV64
