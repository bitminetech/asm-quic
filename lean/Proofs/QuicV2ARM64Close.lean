import Proofs.QuicV2ARM64Second

namespace Quic.V2.ARM64
open Arm64 hiding TraceEvent
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes width)
open Quic.Vget.ARM64 (OS Fetched Entry expectedTrace)
open Registered (Public)

set_option maxHeartbeats 2800000
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Call os} {s t u : State} {v : Nat}

theorem decodeTail (e : Ready a v s) :
    if fits (BitVec.ofNat 64 (clipped a.key)) a.key.second then
      ∃ val rest, Quic.Vget.reference (tailBytes a) = .ok (a.key.second,val,rest)
    else Quic.Vget.reference (tailBytes a) = .error 2 := by
  obtain ⟨t,d⟩ := prepare e
  have n : stagedCount t = BitVec.ofNat 64 (clipped a.key) := by simp [← d.size]
  rw [← n,← d.widthEq e.more,← d.bytes]
  split
  · rename_i yes
    obtain ⟨val,good⟩ := Decode.success yes
    exact ⟨val,_,good⟩
  · rename_i no
    exact Decode.failure no

theorem consumed (a : Call os) (x y : Nat) (ok : result a.bytes = .ok (a.key.first+a.key.second,x,y)) :
    cursor a.key + BitVec.ofNat 64 a.key.second ≠ 0 ∧
    cursor a.key + BitVec.ofNat 64 a.key.second - entryWire a.s =
      BitVec.ofNat 64 (a.key.first+a.key.second) := by
  have len : a.bytes.length = a.key.extent.toNat := by
    simp [Call.bytes,wireBytes,Call.key,originalKey,Registered.publicKey]
  have bound := result_width _ _ _ _ ok
  have endBound : a.key.wire.toNat + a.key.extent.toNat < 2^64 := a.owned.extent
  rw [cursor,relativeAddress,BitVec.add_assoc,← BitVec.ofNat_add]
  constructor
  · intro eq
    have h := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.key.first + a.key.second < 2^64),
      Nat.mod_eq_of_lt (by omega : a.key.wire.toNat + (a.key.first + a.key.second) < 2^64)] at h
    change _ = 0 at h
    omega
  · change a.key.wire + _ - a.key.wire = _
    rw [BitVec.add_comm,BitVec.add_sub_cancel]

theorem finishGood (d : Second a v s t) {y : Nat}
    (ok : result a.bytes = .ok (a.key.first+a.key.second,v,y))
    (w : Work a.s t.mem) (zero : t.readReg64 (.gpr 0) = 0)
    (next : nextCursor t = cursor a.key + BitVec.ofNat 64 a.key.second)
    (value : secondValue t = BitVec.ofNat 64 y) :
    ∃ u, Route a.l.actualEntry t (storesTrace a.key.base (sp a.key) a.key.out ++
      epilogueTrace a.key.base (sp a.key)) [] u ∧ Final a u := by
  have entry := w.reject d.stack d.run
  have out : targetOutput t = entryOut a.s := d.r21
  have ⟨positive,count⟩ := consumed a v y ok
  have h : PublishReturnEntry a.l.actualEntry t := by
    refine ⟨⟨d.pc,d.run,zero,by rw [next];exact positive,entry.stackAligned,entry.image,?_,?_,?_,?_,?_,?_,?_⟩,
      entry.saves,?_⟩
    · rw [d.stack];exact w.read (a.read 112 (by decide))
    · rw [d.stack];exact w.read (a.read 120 (by decide))
    · rw [d.stack];exact w.read (a.read 128 (by decide))
    · rw [out];simpa using w.write (a.outWrite 0 (by decide))
    · rw [out];exact w.write (a.outWrite 8 (by decide))
    · rw [out];exact w.write (a.outWrite 16 (by decide))
    · rw [out];exact a.outBody
    · rw [d.stack,out]
      exact fun i hi j hj => Ne.symm (a.entry.frameOut j hj i (by omega))
  obtain ⟨u,stable,path,pc,run,mem,stack,status,saved⟩ := publish_return_fetched _ _ h
  obtain ⟨back,abi⟩ := restore a w d.stack (stable.trans d.stable) pc run stack saved
  refine ⟨u,?_,back,abi,?_,?_,?_⟩
  · have eq : publishTrace a.l.actualEntry t = storesTrace a.key.base (sp a.key) a.key.out := by
      simp only [publishTrace,storesTrace,d.stack,out];rfl
    rw [eq,d.stack] at path
    exact .body path
  · rw [mem];simp only [publishMemory,Quic.CvPut.ARM64.wordPerm,w.perm]
  · intro p n h
    rw [mem,publishMemory]
    repeat' apply Quic.CvPut.ARM64.wordReadPerm
    exact w.read h
  · rw [ok]
    refine ⟨status,t.mem,w.localMem,?_⟩
    rw [mem,publishMemory,out,next,originalCursor,d.r19,count,value,firstValue,d.r22]

theorem finish (e : Ready a v s) :
    ∃ u, Route a.l.actualEntry s (preparePlan a.key ++ finalPlan a.key) [a.l.actualEntry+144] u ∧
      Final a u := by
  obtain ⟨t,d⟩ := second e
  obtain ⟨m,w,saved,status,mem⟩ := d.effect
  have ref := decodeTail e
  unfold finalPlan
  split
  · rename_i good
    rw [if_pos good] at ref
    obtain ⟨y,rest,ref⟩ := ref
    have result := Decode.pair e.first ref
    rw [ref] at status mem
    dsimp only at mem status
    have work : Work a.s t.mem := mem.symm ▸ w.pair _ _
    obtain ⟨first,second,last⟩ := readPair m (frameBase a.s) (BitVec.ofNat 64 a.key.second) (BitVec.ofNat 64 y)
    obtain ⟨u,path,final⟩ := finishGood d result work status
      (by rw [nextCursor,d.stack,mem,last,saved,first]) (by rw [secondValue,d.stack,mem,second])
    exact ⟨u,d.route.append path,final⟩
  · rename_i bad
    rw [if_neg bad] at ref
    have result := Decode.failed_second e.first ref
    rw [ref] at status mem
    dsimp only at mem status
    have work : Work a.s t.mem := mem.symm ▸ w
    obtain ⟨u,stable,path,ret⟩ := second_reject_fetched _ _ (work.reject d.stack d.run) d.pc status
    rw [d.stack] at path
    exact ⟨u,d.route.append (.body path),rejected a work d.stack (stable.trans d.stable) ret result⟩

end Quic.V2.ARM64
