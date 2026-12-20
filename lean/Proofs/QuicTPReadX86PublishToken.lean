import Proofs.QuicTPReadX86Publication

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



def tokenBitLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1382,8,[(.read,b.fp p,8)]⟩,⟨b.entry+1390,2,[]⟩]

abbrev LimitsReady (a : Invocation os) (m : Bytes) (s : Cpu) (q : Pending) :=
  Publishing os.profile a.b (bytes a.initial.mem) m (bytes s.mem) q
    ((0,mask q.seen)::saved a.initial) 9

theorem tokenBit (e : Loaded l a) (c : Children Cpu) (h : CommitAt a s 1382)
    (src : s.regs.rsi = cell os.profile a.b 168) (mem : LimitsReady a m s q) :
    ∃ t, Route engine os.profile a.b c ((tokenBitLog os.profile a.b).map Observation.step) s t ∧
      CommitAt a t (if q.token.isSome then 1392 else 1414) ∧ t.regs.rsi = cell os.profile a.b 168 ∧
      LimitsReady a m t q := by
  let u := outputOp3 s
  have pc : u.rip = a.b.entry + 1390 := by
    change s.rip+8 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (tokenBitLog os.profile a.b) s (outputOp4 u) := by
    have r := (outputOpStep3 e h.frame h.live h.pc).append
      (outputOpStep4 (s := u) e (h.frame.sameMem rfl) h.live pc)
    simpa [observe,h.pc,h.sp,pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,tokenBitLog] using r
  have kept := mem.prepared.words.saved.keep (t := bytes s.mem) (by
    intro i val hv
    have eq := List.mem_map_of_mem (f := Prod.fst) hv
    simp [saved] at eq
    rw [show frame os.profile = 248 by cases os <;> rfl]
    omega) e.geometry mem.scratch
  have value := kept.value 0 (mask q.seen) List.mem_cons_self
  have access := e.geometry.frameWord (off := 0) (w := 8) (by cases os <;> decide) (by decide)
  rw [show cell os.profile a.b 0 = a.b.fp os.profile by simp [cell]] at value
  simp at access
  have scope : Scoped os.profile a.b (tokenBitLog os.profile a.b) :=
    .cons (e.geometry.observed (d := 1382) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.read,a.b.fp os.profile,8))
        (show reads os.profile a.b (a.b.fp os.profile) 8 from
          .inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _) access)))))
      (.cons (e.geometry.observed (d := 1390) (by rw [size os];decide) (by decide) noAccess) .empty)
  have cond : Cc.e.eval u.flags = decide (mask q.seen &&& 4 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q s.regs.rsp &&& 4) s.undefBit.1 s.flags) = _
    rw [h.sp,read_word s.mem (a.b.fp os.profile) (subvalid e.geometry.scratch access),value]
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp
  have run := Route.block (c := c) path scope
  unfold outputOp4 at run
  rw [cond] at run
  simp only [decide_eq_true_eq,token_test mem.prepared.tracked] at run
  cases tok : q.token with
  | none =>
    simp only [tok,if_true] at run
    have target : u.rip + 2 + 22 = a.b.entry + 1414 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1414) = true :=
      (e.executable _ (e.geometry.site (d := 1414) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.df,h.ambient,h.bank⟩,src,mem⟩
  | some v =>
    simp only [tok,Option.some_ne_none,if_false] at run
    have target : u.rip + 2 = a.b.entry + 1392 := by rw [pc,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.df,h.ambient,h.bank⟩,src,mem⟩

def tokenSetupLog (b : Buffers) : List Event :=
  [⟨b.entry+1392,7,[]⟩,
   ⟨b.entry+1399,5,[]⟩]

theorem tokenSetupScope (e : Loaded l a) : Scoped os.profile a.b (tokenSetupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1392)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1399)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


def sendTokenLog (p : Profile) (b : Buffers) :=
  tokenSetupLog b ++ transferLog p b 1404 168 144 16

theorem sendToken (e : Loaded l a) (c : Children Cpu) (h : CommitAt a s 1392)
    (src : s.regs.rsi = cell os.profile a.b 168) (mem : LimitsReady a m s q) (ok : q.token = some v) :
    ∃ t, Route engine os.profile a.b c ((sendTokenLog os.profile a.b).map Observation.step) s t ∧
      CommitAt a t 1406 ∧ BeforeFlag a.b (bytes a.initial.mem) (bytes t.mem) q := by
  let u := outputOp5 s
  let w := outputOp6 u
  have p1 : u.rip = a.b.entry+1399 := by
    change s.rip+7 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p2 : w.rip = a.b.entry+1404 := by
    change u.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (tokenSetupLog a.b) s w := by
    simpa [observe,h.pc,p1,tokenSetupLog] using (outputOpStep5 e h.frame h.live h.pc).append
      (outputOpStep6 (s := u) e (h.frame.sameMem rfl) h.live p1)
  have hw : CommitAt a w 1404 := ⟨h.frame.sameMem rfl,h.live,p2,h.sp,h.conn,h.df,h.ambient,h.bank⟩
  have plan : Transfer os.profile a.b 1404 168 144 16 :=
    ⟨.inr rfl,by cases os <;> decide,by decide⟩
  obtain ⟨t,run,ht,cp,_⟩ := transfer e c plan hw src (congrArg (· + 144) h.conn) rfl
  refine ⟨t,?_,ht,mem.hasToken e.geometry ok cp.same ?_⟩
  · rw [sendTokenLog,List.map_append];exact (Route.block path (tokenSetupScope e)).append run
  · rw [tokenBase,show stageOffset os.profile = 96 by cases os <;> rfl]
    exact cp.copied

end Quic.TPRead.X86_64
