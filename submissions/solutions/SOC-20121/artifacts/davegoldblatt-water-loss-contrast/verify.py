from fractions import Fraction as F
rows={'Abruzzo':(479,556),'Mezzogiorno':(479,479),'Center':(482,487),'North':(332,343),'Italy':(414,420)}
for place,(a,b) in rows.items():
 change=F(1000-a,1000-b)-1
 print(place,'loss pp; relative loss %; extra input % at fixed delivery:',round((b-a)/10,2),round(100*(b/a-1),2),round(100*float(change),2))
assert rows['Abruzzo'][0]==rows['Mezzogiorno'][0] and F(521,444)>1
