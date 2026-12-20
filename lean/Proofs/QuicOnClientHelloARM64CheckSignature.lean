import Proofs.QuicOnClientHelloProtocolStore
import Proofs.QuicOnClientHelloARM64ExecuteSignature
import Proofs.QuicOnClientHelloARM64SignatureSites

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def checkSigLog (b : Buffers) : List Event :=
  [⟨b.entry+1728,4,[]⟩,
   ⟨b.entry+1732,4,[]⟩,
   ⟨b.entry+1736,4,[]⟩,
   ⟨b.entry+1740,4,[]⟩]

theorem checkSigScope (e : Loaded l a) : Scoped os.profile a.b (checkSigLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1728)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1732)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1736)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1740)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkSignature (e : Loaded l a) (z : SignatureImage a) (rest : Children Arm64.State)
    (h : Staged .signature a s cur payload xs q mark) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a (protocolChildren a (signatureChildren a rest))))
      ((checkSigLog a.b).map Observation.step ++
        [.nested .signature (.inr (.inr (.inr (.inl (signatureLog os.profile a.b payload)))))]) s t ∧
      LoopAt a t 1744 (endOf cur payload) xs q mark ∧
      wordAt (bytes t.mem) (slot os.profile a.b 8) = (SigalgsOk.reference payload).2 := by
  have g := h.stage.loop.scan
  have f := g.exit
  have target := (signatureAddresses e.located e.link e.incoming.1).1
  have p0 : s.pc = a.b.entry + 1728 := f.pc
  let u1 := inst1728 s
  have r0 := at_inst1728 (s := s) e f.frame f.live p0
  have p1 : u1.pc = a.b.entry + 1732 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst1732 u1
  have r1 := at_inst1732 (s := u1) e f.frame f.live p1
  have p2 : u2.pc = a.b.entry + 1736 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst1736 u2
  have r2 := at_inst1736 (s := u2) e f.frame f.live p2
  have p3 : u3.pc = a.b.entry + 1740 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst1740 u3
  have r3 := at_inst1740 (s := u3) e f.frame f.live p3
  have path : Path engine os.profile a.b (checkSigLog a.b) s u4 :=
    r0.append (r1.append (r2.append r3))
  have atChild : u4.pc = a.b.child .signature := by
    change u3.pc + 18446744073709547268 = _
    rw [p3,target,BitVec.add_assoc,BitVec.sub_eq_add_neg];cases os <;> rfl
  have link : u4.readReg64 .lr = a.b.entry + 1744 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc];rfl
  have arg : SigalgsOk.ARM64.span u4 = a.b.stage := h.base
  have cap : SigalgsOk.ARM64.count u4 = slot os.profile a.b 0 := by
    change s.sp+0 = _
    rw [f.sp];cases os <;> rfl
  have out : SigalgsOk.ARM64.output u4 = slot os.profile a.b 8 := by
    change s.sp+8 = _
    rw [f.sp];cases os <;> rfl
  obtain ⟨cert,key⟩ := certifySignature (s := u4) e z f.frame atChild f.live f.sp arg cap out
    h.stage.size h.stage.count link h.stage.copied
  obtain ⟨t,run,back,_,live,frame,mem⟩ := executeSignature e rest payload cert key
  obtain ⟨ft,store⟩ := store_at (s := u4) (t := t) e f.frame (e.geometry.slotWord (i := 8) (by omega)) mem
  obtain ⟨edit,value⟩ := protocolStore e.geometry store
  have returned : t.pc = a.b.entry + 1744 := by rw [back];cases os <;> rfl
  refine ⟨t,(Route.block path (checkSigScope e)).append run,?_,value⟩
  have vec := congrArg Arm64.State.vregs frame.2
  have stk := congrArg Arm64.State.sp frame.2
  refine loopChange e h.stage.loop edit.localChange ft live returned
    vec stk ?_
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact frame.1 _ (by decide) (by decide) (by decide) (by decide) (by decide)

end Quic.OnClientHello.ARM64
