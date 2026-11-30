from fractions import Fraction as F
docs=[25,46,213,30,45,16,59,61]; assert sum(docs)==495 and sum([7,2,2,11,1,4,2,1])==30 and 320+60+122==502
proc=docs[1]+docs[2];alln=sum(docs)
print('Process share in all documents and excluding social media:',round(float(F(proc,alln)),4),round(float(F(proc,alln-61)),4))
print('Records requiring reclassification to erase majority:',proc-alln//2)
