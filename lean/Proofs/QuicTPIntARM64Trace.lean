import Expected.QuicTPIntARM64Trace
import Proofs.QuicTPIntARM64Call
import Proofs.QuicVlenARM64
import Proofs.QuicVputARM64

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

set_option maxHeartbeats 2500000

private theorem stageExists {base : Word} {stage : Fin 3} {s t : State} {wire : List UInt8}
    (h : StagedCall base stage s t wire) : ∃ o, StageObserved base stage s t wire o := by
  obtain ⟨initial, ret, tr, setup, leaf, copy, pre, p0, p1, p2, lr, cap, width, sp⟩ := h
  exact ⟨⟨_, tr, _⟩, initial, ret, setup, leaf, copy, pre, p0, p1, p2, lr, cap, width, sp, rfl, rfl⟩

private theorem stagePublic {base : Word} {stage : Fin 3} {s s' t t' : State}
    {w w' : List UInt8} {o o' : StageObservation}
    (left : StageObserved base stage s t w o) (right : StageObserved base stage s' t' w' o')
    (stack : s.sp = s'.sp) (dst : ptr s 0 = ptr s' 0) (len : w.length = w'.length) : o = o' := by
  obtain ⟨i, r, _, leaf, _, pre, p0, p1, p2, lr, cap, width, sp, setup, copied⟩ := left
  obtain ⟨i', r', _, leaf', _, pre', p0', p1', p2', lr', cap', width', sp', setup', copied'⟩ := right
  have equivalent : Quic.Vput.ARM64.PublicEquivalent (writerBase base) (writerBase base) i i' :=
    ⟨rfl, show ptr i 0 = ptr i' 0 by rw [p0,p0',stack],
      show ptr i 1 = ptr i' 1 by rw [p1,p1',stack],
      show ptr i 2 = ptr i' 2 by rw [p2,p2',stack],
      show ptr i 30 = ptr i' 30 by rw [lr,lr'], by rw [width,width',len], by rw [cap,cap']⟩
  have obs := Quic.Vput.ARM64.equal.publicControlAndAddresses _ _ _ _ pre pre' equivalent
  rw [leaf, leaf'] at obs
  have leafObs : o.writer = o'.writer := Option.some.inj obs
  have setupObs : o.setup = o'.setup := by rw [setup, setup']; simp only [writerTrace, stack]
  have copyObs : o.copy = o'.copy := by
    rw [copied, copied']
    simp only [copySetupTrace, sp, sp', stack, dst, len]
  cases o
  cases o'
  cases setupObs
  cases leafObs
  cases copyObs
  rfl

private theorem idLength (s : State) (e : CallEntry base s) :
    (idWire s e).length = Quic.Vput.widthClass (s.mem.read64 (ptr s 0)) := by
  unfold idWire
  rw [Quic.Vput.encode_loopBytes, Quic.Vput.loopBytes_length]

private theorem valueLength (s : State) (e : CallEntry base s) :
    (valueWire s e).length = Quic.Vput.widthClass (s.mem.read64 (ptr s 1)) := by
  unfold valueWire
  rw [Quic.Vput.encode_loopBytes, Quic.Vput.loopBytes_length]

private theorem lengthLength (s : State) (e : CallEntry base s) : (lengthWire s e).length = 1 := by
  have ref := Quic.TPInt.reference_equal (UInt64.ofBitVec (s.mem.read64 (ptr s 0)))
    (UInt64.ofBitVec (s.mem.read64 (ptr s 1))) 0 e.idBound e.valueBound
  have wire : lengthWire s e = [UInt8.ofNat (valueWire s e).length] := ref.2.1
  rw [wire]
  rfl

private theorem sameFuel {s t : State}
    (h : Quic.Vput.widthClass (s.mem.read64 (s.readReg64 .x0)) =
      Quic.Vput.widthClass (t.mem.read64 (t.readReg64 .x0))) :
    Quic.Vlen.ARM64.fuel s = Quic.Vlen.ARM64.fuel t := by
  let convert (w : Nat) := if w = 1 then 8 else if w = 2 then 11 else if w = 4 then 13 else 14
  have formula (v : State) : Quic.Vlen.ARM64.fuel v =
      convert (Quic.Vput.widthClass (v.mem.read64 (v.readReg64 .x0))) := by
    unfold Quic.Vlen.ARM64.fuel Quic.Vput.widthClass convert
    dsimp
    split <;> simp_all
    split <;> simp_all
    split <;> simp_all
    split <;> simp_all
  rw [formula s, formula t, h]

theorem trace_equal : TraceExpected := by
  intro base
  constructor
  · intro s e
    obtain ⟨v,u,a,b,c,d,f,g,h,t,wtr,ftr,exec⟩ := call_equal base s e
    have part := exec
    rcases part with ⟨_,_,_,callI,_,callL,_,callV,_⟩
    obtain ⟨oi, hi⟩ := stageExists callI
    obtain ⟨ol, hl⟩ := stageExists callL
    obtain ⟨ov, hv⟩ := stageExists callV
    exact ⟨⟨_, wtr, _, oi, _, ol, _, ov, _, ftr⟩, v,u,a,b,c,d,f,g,h,t,
      exec,hi,hl,hv,rfl,rfl,rfl,rfl,rfl⟩
  · intro s t es et os ot pub obsS obsT
    obtain ⟨v,u,a,b,c,d,f,g,h,z,exec,si,sl,sv,pr,br0,br1,br2,br3⟩ := obsS
    obtain ⟨v',u',a',b',c',d',f',g',h',z',exec',ti,tl,tv,pr',br0',br1',br2',br3'⟩ := obsT
    rcases exec with ⟨_,width,_,_,_,_,_,_,_,_,_,_,_,_,finish,_,pre,p0,p1,p30,vin,
      sa,sc,sf,sb,da,dc,df,sh,dh⟩
    rcases exec' with ⟨_,width',_,_,_,_,_,_,_,_,_,_,_,_,finish',_,pre',p0',p1',p30',vin',
      sa',sc',sf',sb',da',dc',df',sh',dh'⟩
    have stack : stackBase s = stackBase t := by unfold stackBase; rw [pub.stack]
    have s0 : ptr s 0 = ptr t 0 := pub.args 0
    have s1 : ptr s 1 = ptr t 1 := pub.args 1
    have s2 : ptr s 2 = ptr t 2 := pub.args 2
    have s3 : ptr s 3 = ptr t 3 := pub.args 3
    have wi : (idWire s es).length = (idWire t et).length := by rw [idLength, idLength, pub.idWidth]
    have wl : (lengthWire s es).length = (lengthWire t et).length := by rw [lengthLength, lengthLength]
    have wv : (valueWire s es).length = (valueWire t et).length := by rw [valueLength, valueLength, pub.valueWidth]
    change ptr c 0 = copyAt (stackBase s) (idWire s es).length at dc
    change ptr c' 0 = copyAt (stackBase t) (idWire t et).length at dc'
    change ptr f 0 = copyAt (stackBase s) ((idWire s es).length+(lengthWire s es).length) at df
    change ptr f' 0 = copyAt (stackBase t) ((idWire t et).length+(lengthWire t et).length) at df'
    have idObs := stagePublic si ti (sa.trans (stack.trans sa'.symm)) (by rw [da,da',stack]) wi
    have lenObs := stagePublic sl tl (sc.trans (stack.trans sc'.symm)) (by rw [dc,dc',stack,wi]) wl
    have valObs := stagePublic sv tv (sf.trans (stack.trans sf'.symm)) (by rw [df,df',stack,wi,wl]) wv
    have pe : Quic.Vlen.ARM64.PublicEquivalent (widthBase base) (widthBase base) v v' :=
      ⟨rfl, show ptr v 0 = ptr v' 0 by rw [p0,p0',s1],
        show ptr v 1 = ptr v' 1 by rw [p1,p1',stack], show ptr v 30 = ptr v' 30 by rw [p30,p30'],
        sameFuel (show Quic.Vput.widthClass (v.mem.read64 (ptr v 0)) =
          Quic.Vput.widthClass (v'.mem.read64 (ptr v' 0)) by rw [vin,vin',pub.valueWidth])⟩
    have widthObs' := Quic.Vlen.ARM64.public_trace _ _ _ _ pre pre' pe
    rw [width, width'] at widthObs'
    have widthObs : os.width = ot.width := Option.some.inj widthObs'
    have prObs : os.prologue = ot.prologue := by
      rw [pr,pr']
      simp only [prefixTrace, saveBase, pub.stack, s0,s1,s2]
    have zObs : os.bridgeZero = ot.bridgeZero := br0.trans br0'.symm
    have aObs : os.bridgeOne = ot.bridgeOne := by rw [br1,br1']; simp only [bridgeTrace, sb, sb', stack]
    have bObs : os.bridgeTwo = ot.bridgeTwo := br2.trans br2'.symm
    have cObs : os.bridgeThree = ot.bridgeThree := br3.trans br3'.symm
    let n := ((idWire s es ++ lengthWire s es) ++ valueWire s es).length
    have ne : ((idWire t et ++ lengthWire t et) ++ valueWire t et).length = n := by
      simp only [n, List.length_append, wi, wl, wv]
    change (if (s.mem.read64 (ptr s 2)).toNat < n then _ else _) at finish
    change (if (t.mem.read64 (ptr t 2)).toNat < ((idWire t et ++ lengthWire t et) ++ valueWire t et).length then _ else _) at finish'
    rw [ne, ← pub.capacity] at finish'
    have restore : restoreTrace base h = restoreTrace base h' := by simp only [restoreTrace, sh, sh', stack]
    have header : publishSetupTrace base h = publishSetupTrace base h' := by
      exact congrArg (fun p : Word => ([⟨addr base 78, [], [(p, 8)]⟩, ⟨addr base 79, [], []⟩] : List Observation))
        (dh.trans (s3.trans dh'.symm))
    have finishObs : os.finish = ot.finish := by
      split at finish <;> rename_i cmp
      · rw [if_pos cmp] at finish'
        rw [finish.1, finish'.1, restore]
      · rw [if_neg cmp] at finish'
        have left : os.finish = capacityTrace base ++ publishSetupTrace base h ++
            publicationEvents base (stackBase s) (ptr s 3+8) true n ++ restoreTrace base h := finish.1
        have right : ot.finish = capacityTrace base ++ publishSetupTrace base h' ++
            publicationEvents base (stackBase t) (ptr t 3+8) true
              ((idWire t et ++ lengthWire t et) ++ valueWire t et).length ++ restoreTrace base h' := finish'.1
        rw [left, right, restore, header, stack, s3, ne]
    cases os
    cases ot
    cases prObs
    cases widthObs
    cases zObs
    cases idObs
    cases aObs
    cases lenObs
    cases bObs
    cases valObs
    cases cObs
    cases finishObs
    rfl

end Quic.TPInt.ARM64
